import { defineTest } from '#harness';

export default defineTest({
	spec: ['lib.reactivity.set.constructor'],
	description: 'new SvelteSet throws a TypeError for falsy non-iterable arguments (0, false, NaN, 0n), as new Set does (production mode); the empty string is iterable',
	kind: 'runtime',

	test({ module: m, assert }) {
		assert.equal(new m.SvelteSet('').size, 0);
		for (const v of [0, false, NaN, 0n]) {
			assert.throws(() => new m.SvelteSet(v), TypeError, String(v));
		}
	}
});
