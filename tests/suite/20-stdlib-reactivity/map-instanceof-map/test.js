import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.reactivity.builtins.subclass"],
	description: "A SvelteMap is a Map: instanceof Map, and the built-in Map methods operate on its entries",
	kind: "runtime",

	test({ module: m, assert }) {
		const map = new m.SvelteMap([['a', 1]]);
		assert.ok(map instanceof Map);
		assert.equal(Map.prototype.get.call(map, 'a'), 1);
		Map.prototype.set.call(map, 'b', 2);
		assert.equal(map.get('b'), 2);
		assert.equal(Object.prototype.toString.call(map), '[object Map]');
	}
});
