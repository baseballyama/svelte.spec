import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.reactivity.map.constructor-invalid"],
	description: "new SvelteMap throws a TypeError for a non-iterable argument a falsy non-iterable argument or a non-object entry (development mode)",
	kind: "runtime",
	compileOptions: {"dev":true},

	test({ module: m, assert }) {
		assert.throws(() => new m.SvelteMap(5), TypeError);
		assert.throws(() => new m.SvelteMap([1]), TypeError);
		assert.throws(() => new m.SvelteMap(['ab']), TypeError);
		for (const v of [0, false, NaN, 0n]) {
			assert.throws(() => new m.SvelteMap(v), TypeError, String(v));
		}
	}
});
