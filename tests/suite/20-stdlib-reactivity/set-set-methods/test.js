import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.reactivity.set.set-methods"],
	description: "isDisjointFrom, isSubsetOf and isSupersetOf re-run when the receiver changes; a SvelteSet argument is read reactively",
	kind: "runtime",

	test({ module: m, assert, flushSync }) {
		const set = new m.SvelteSet([1, 2]);
		const other = new m.SvelteSet([1, 2, 3]);
		const log = [];
		const stops = [
			m.watch(log, () => 'disjoint ' + set.isDisjointFrom(new Set([5]))),
			m.watch(log, () => 'subset ' + set.isSubsetOf(other)),
			m.watch(log, () => 'superset ' + set.isSupersetOf(new Set([1])))
		];
		flushSync();
		assert.deepEqual(log.splice(0).sort(), ['disjoint true', 'subset true', 'superset true']);
		set.add(5);
		flushSync();
		assert.deepEqual(log.splice(0).sort(), ['disjoint false', 'subset false', 'superset true']);
		other.add(5);
		flushSync();
		assert.deepEqual(log.splice(0), ['subset true']);
		stops.forEach((s) => s());
	}
});
