module qsym.absorption;

import qsym.number : Rational;

@safe:

struct AbsorptionRow {
	uint[] successors;
	Rational[] weights;
	Rational emission;
}

struct AbsorptionSolution {
	Rational[] values, bounds;
	Rational contraction;
}

// Solve both (I-Q)v=e and (I-Q)w=1 in one elimination. The certificate
// checks the original rows, so row operations never enter the Lean export.
bool solveAbsorption(AbsorptionRow[] rows, out AbsorptionSolution solution) {
	auto n = rows.length;
	if (!n || n > 32) return false;
	auto a = new Rational[][](n);
	foreach (i, row; rows) {
		if (row.successors.length != row.weights.length || row.emission < Rational(0)) return false;
		a[i] = new Rational[](n + 2);
		a[i][i] = Rational(1);
		foreach (k, j; row.successors) {
			if (j >= n || row.weights[k] < Rational(0)) return false;
			a[i][j] = a[i][j] - row.weights[k];
		}
		a[i][n] = row.emission;
		a[i][n + 1] = Rational(1);
	}
	foreach (i; 0 .. n) {
		auto pivot = i;
		while (pivot < n && a[pivot][i].zero) ++pivot;
		if (pivot == n) return false;
		auto swap = a[i];
		a[i] = a[pivot];
		a[pivot] = swap;
		auto scale = a[i][i].inverse;
		foreach (j; i .. n + 2) a[i][j] = a[i][j] * scale;
		foreach (k; 0 .. n) {
			if (i == k || a[k][i].zero) continue;
			auto factor = a[k][i];
			foreach (j; i .. n + 2) {
				a[k][j] = a[k][j] - factor * a[i][j];
				if (a[k][j].words > 128) return false;
			}
		}
	}
	Rational rewardScale = Rational(1), maxBound;
	foreach (row; rows)
		if (rewardScale < row.emission) rewardScale = row.emission;
	foreach (row; a) {
		auto value = row[n], bound = rewardScale * row[n + 1];
		if (value < Rational(0) || bound < value || bound < Rational(1)) return false;
		if (maxBound < bound) maxBound = bound;
		solution.values ~= value;
		solution.bounds ~= bound;
	}
	solution.contraction = Rational(1) - maxBound.inverse;
	return true;
}
