import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.reactivity.set.set-like-result"],
	description: "difference, intersection, symmetricDifference and union return a new SvelteSet and re-run when the receiver changes",
	kind: "runtime",

	test({ module: m, assert, flushSync }) {
		const set = new m.SvelteSet([1, 2]);
		const arg = new Set([2, 3]);
		for (const [name, expected] of [
			['difference', [1]],
			['intersection', [2]],
			['symmetricDifference', [1, 3]],
			['union', [1, 2, 3]]
		]) {
			const result = set[name](arg);
			assert.ok(result instanceof m.SvelteSet, name);
			assert.notEqual(result, set);
			assert.deepEqual([...result], expected, name);
		}
		const log = [];
		const stop = m.watch(log, () => [...set.union(arg)].join(','));
		flushSync();
		set.add(4);
		flushSync();
		assert.deepEqual(log, ['1,2,3', '1,2,4,3']);
		stop();
	}
});
