import { defineTest } from '#harness';

export default defineTest({
	spec: ['lib.reactivity.map.constructor-unvalidated'],
	description: 'in production mode, new SvelteMap creates an empty map for falsy arguments (0, false, NaN, 0n, the empty string); the server variant is the native Map and throws a TypeError for the non-iterable ones',
	kind: 'runtime',

	test({ module: m, assert, mode }) {
		assert.equal(new m.SvelteMap('').size, 0);
		for (const v of [0, false, NaN, 0n]) {
			if (mode === 'server') {
				assert.throws(() => new m.SvelteMap(v), TypeError, String(v));
			} else {
				assert.equal(new m.SvelteMap(v).size, 0, String(v));
			}
		}
	}
});
