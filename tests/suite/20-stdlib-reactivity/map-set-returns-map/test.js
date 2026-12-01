import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.reactivity.map.set-returns"],
	description: "set returns the map, so calls can be chained",
	kind: "runtime",

	test({ module: m, assert }) {
		const map = new m.SvelteMap();
		assert.equal(map.set('a', 1).set('b', 2), map);
		assert.equal(map.size, 2);
	}
});
