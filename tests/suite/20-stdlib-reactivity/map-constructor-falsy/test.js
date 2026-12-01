import { defineTest } from '#harness';

export default defineTest({
	spec: ['lib.reactivity.map.constructor-invalid'],
	description: 'new SvelteMap throws a TypeError for falsy non-iterable arguments (0, false, NaN, 0n), as new Map does (production mode); the empty string is iterable',
	kind: 'runtime',

	test({ module: m, assert }) {
		assert.equal(new m.SvelteMap('').size, 0);
		for (const v of [0, false, NaN, 0n]) {
			assert.throws(() => new m.SvelteMap(v), TypeError, String(v));
		}
	}
});
