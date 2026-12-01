import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.reactivity.map.constructor"],
	description: "new SvelteMap(iterable) copies the entries in order; no argument, undefined and null give an empty map",
	kind: "runtime",

	test({ module: m, assert }) {
		const map = new m.SvelteMap([['b', 2], ['a', 1], ['b', 3]]);
		assert.deepEqual([...map], [['b', 3], ['a', 1]]);
		assert.equal(map.size, 2);
		assert.equal(new m.SvelteMap().size, 0);
		assert.equal(new m.SvelteMap(undefined).size, 0);
		assert.equal(new m.SvelteMap(null).size, 0);
		const from_map = new m.SvelteMap(new Map([[1, 'x']]));
		assert.equal(from_map.get(1), 'x');
	}
});
