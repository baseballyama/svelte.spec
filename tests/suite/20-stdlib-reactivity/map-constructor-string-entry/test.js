import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.reactivity.map.constructor-invalid"],
	description: "new SvelteMap throws a TypeError for an entry that is a string, as new Map does (production mode)",
	kind: "runtime",

	test({ module: m, assert }) {
		assert.throws(() => new m.SvelteMap(5), TypeError);
		assert.throws(() => new m.SvelteMap([1]), TypeError);
		assert.throws(() => new m.SvelteMap(['ab']), TypeError);
	}
});
