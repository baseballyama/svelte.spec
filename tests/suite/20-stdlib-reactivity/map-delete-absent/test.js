import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.reactivity.map.delete-absent"],
	description: "delete of an absent key returns false and re-runs nothing",
	kind: "runtime",

	test({ module: m, assert, flushSync }) {
		const map = new m.SvelteMap([['a', 1]]);
		const log = [];
		const stops = [
			m.watch(log, () => map.get('x')),
			m.watch(log, () => [...map.keys()].length),
			m.watch(log, () => map.size)
		];
		flushSync();
		assert.deepEqual(log.splice(0), [undefined, 1, 1]);
		assert.equal(map.delete('x'), false);
		flushSync();
		assert.deepEqual(log.splice(0), []);
		assert.equal(map.delete('a'), true);
		stops.forEach((s) => s());
	}
});
