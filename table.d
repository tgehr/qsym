module qsym.table;
import util.hashtable:HashMap,Storage;
import std.traits:hasIndirections;

/// The hash of a key where none is given. A key of 64 bits is two numbers
/// side by side here, a law and a term, a term and its context, two
/// multisets: `(a<<32)|b`. The hash of an integer is the integer, and the
/// pinned table takes its low bits for the slot, which suits keys that
/// are dense. Of such a pair the low bits are those of `b` alone: all pairs
/// with one `b` start at one slot and are probed one after the other, and
/// those of the next `b` begin in the middle of them. So a key of 64 bits
/// is multiplied out over the word first, as the pinned table does it for
/// keys that are not integers; then the slot depends on both halves.
private template defaultHash(K){
	static if(is(K==ulong)) size_t defaultHash(ulong key)@safe pure nothrow @nogc{ return cast(size_t)((key*0x9e3779b97f4a7c15UL)>>>32); }
	else alias defaultHash=hashOf;
}

/// Value-only facade over tgehr/util. The pinned implementation is @system.
/// These three @trusted operations are the adapter's memory-safety boundary:
/// no entry pointer/reference escapes, keys are immutable strings or plain
/// values, and values are copied. Callers must not share a mutable map across
/// threads. Compact storage is sufficient because references never escape.
struct Table(K,V,alias hash=defaultHash!K){
	static assert(!hasIndirections!K|| is(K==string),"keys must be values or immutable strings");
	static assert(!hasIndirections!V|| is(V==string),"values must be values or immutable strings");
	static assert(__traits(isPOD,K)&&__traits(isPOD,V),"custom lifetime hooks are unsupported");
	static assert(__traits(compiles,()@safe{
		K key;V value;
		auto h=hash(key);auto same=key==key;
		auto copy=value;copy=value;
	}),"key/hash/value operations must themselves be memory-safe");
	private alias Raw=HashMap!(K,V,(a,b)=>a==b,hash,Storage.compact);
	private Raw raw;
	@trusted bool contains(K key){ return key in raw; }
	@trusted V get(K key,V fallback){ return raw.get(key,fallback); }
	@trusted void set(K key,V value){ raw[key]=value; }
}

@safe unittest{
	auto t=Table!(uint,uint)();
	assert(!t.contains(1)); t.set(1,10); assert(t.get(1,0)==10);
	t.set(1,20); assert(t.get(1,0)==20);
	// Full equality must resolve collisions, regardless of hash quality.
	auto c=Table!(uint,uint,(uint _)=>size_t(0))();
	foreach(i;0..1000) c.set(i,i*2);
	foreach(i;0..1000) assert(c.get(i,uint.max)==i*2);
	// Pairs with one low half go to different slots: a thousand laws at
	// one term take a thousand of 1024 slots.
	bool[1024] taken;
	foreach(ulong law;0..1000){
		auto slot=defaultHash!ulong((law<<32)|7)&1023;
		assert(!taken[slot]); taken[slot]=true;
	}
	auto pairs=Table!(ulong,uint)();
	foreach(ulong law;0..1000) pairs.set((law<<32)|7,cast(uint)law);
	foreach(ulong law;0..1000) assert(pairs.get((law<<32)|7,uint.max)==law);
	assert(!pairs.contains((1000UL<<32)|7)&&!pairs.contains(8));
}
