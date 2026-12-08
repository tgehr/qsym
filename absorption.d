module qsym.absorption;

import qsym.number : Rational;

@safe:

struct AbsorptionRow {
	uint[] successors;
	Rational[] weights;
	Rational emission;
}

// A strict sum needs both calls at the previous depth. Flat iteration
// therefore remains missing at precisely the states with an infinite path.
bool[] absorptionStalls(AbsorptionRow[] rows) {
	auto stalled = new bool[rows.length];
	foreach (i, row; rows) stalled[i] = row.successors.length != 0;
	bool changed;
	do {
		changed = false;
		foreach (i, row; rows) {
			if (!stalled[i]) continue;
			bool continues;
			foreach (j; row.successors) if (stalled[j]) { continues = true; break; }
			if (!continues) { stalled[i] = false; changed = true; }
		}
	} while (changed);
	return stalled;
}

struct AbsorptionSolution {
	Rational[] values, bounds;
	// When requested, entry [terminal state][initial state] is the hit weight.
	Rational[][] hits;
	Rational contraction;
}

// Solve both (I-Q)v=e and (I-Q)w=1 in one elimination. The certificate
// checks the original rows, so row operations never enter the Lean export.
bool solveAbsorption(AbsorptionRow[] rows, out AbsorptionSolution solution, bool terminalWeights = false) {
	auto n = rows.length;
	if (!n || n > 32) return false;
	size_t[] terminals;
	if (terminalWeights) {
		foreach (i, row; rows)
			// In column mode the caller marks returning rows by unit
			// emission. A rejected terminal has neither a reward nor a visit.
			if (!row.successors.length && !row.emission.zero) terminals ~= i;
	}
	// In a class with no positive path to a reward, every approximation
	// has zero payoff. This also applies to closed recurrent classes, for
	// which I-Q can be singular. The check still uses every original edge.
	auto productive = new bool[n];
	foreach (i, row; rows) {
		if (row.successors.length != row.weights.length || row.emission < Rational(0)) return false;
		productive[i] = !row.emission.zero;
		foreach (k, j; row.successors)
			if (j >= n || row.weights[k] < Rational(0)) return false;
	}
	bool changed;
	do {
		changed = false;
		foreach (i, row; rows) {
			if (productive[i]) continue;
			foreach (k, j; row.successors) {
				if (row.weights[k].zero || !productive[j]) continue;
				productive[i] = changed = true;
				break;
			}
		}
	} while (changed);

	auto width = n + 2 + terminals.length;
	auto a = new Rational[][](n);
	foreach (i, row; rows) {
		a[i] = new Rational[](width);
		a[i][i] = Rational(1);
		if (!productive[i]) continue;
		foreach (k, j; row.successors)
			a[i][j] = a[i][j] - row.weights[k];
		a[i][n] = row.emission;
		a[i][n + 1] = Rational(1);
		foreach (j, terminal; terminals)
			if (i == terminal) a[i][n + 2 + j] = Rational(1);
	}
	foreach (i; 0 .. n) {
		auto pivot = i;
		while (pivot < n && a[pivot][i].zero) ++pivot;
		if (pivot == n) return false;
		auto swap = a[i];
		a[i] = a[pivot];
		a[pivot] = swap;
		auto scale = a[i][i].inverse;
		foreach (j; i .. width) a[i][j] = a[i][j] * scale;
		foreach (k; 0 .. n) {
			if (i == k || a[k][i].zero) continue;
			auto factor = a[k][i];
			foreach (j; i .. width) {
				a[k][j] = a[k][j] - factor * a[i][j];
				if (a[k][j].words > 128) return false;
			}
		}
	}
	Rational rewardScale = Rational(1), maxBound;
	foreach (row; rows)
		if (rewardScale < row.emission) rewardScale = row.emission;
	foreach (i, row; a) {
		auto value = row[n], bound = rewardScale * row[n + 1];
		if (value < Rational(0) || bound < value || bound < Rational(productive[i] ? 1 : 0)) return false;
		if (maxBound < bound) maxBound = bound;
		solution.values ~= value;
		solution.bounds ~= bound;
	}
	if (terminalWeights) {
		solution.hits = new Rational[][](n);
		foreach (j, terminal; terminals) {
			foreach (i, row; a) {
				auto hit = row[n + 2 + j];
				if (hit < Rational(0) || solution.bounds[i] < hit) return false;
				solution.hits[terminal] ~= hit;
			}
		}
	}
	solution.contraction = maxBound.zero ? Rational(0) : Rational(1) - maxBound.inverse;
	return true;
}
