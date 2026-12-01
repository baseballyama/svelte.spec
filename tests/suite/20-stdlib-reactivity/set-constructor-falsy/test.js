import { defineTest } from '#harness';

export default defineTest({
	spec: ['lib.reactivity.set.constructor-unvalidated'],
	description: 'in production mode, new SvelteSet creates an empty set for falsy arguments (0, false, NaN, 0n, the empty string); the server variant is the native Set and throws a TypeError for the non-iterable ones',
	kind: 'runtime',

	test({ module: m, assert, mode }) {
		assert.equal(new m.SvelteSet('').size, 0);
		for (const v of [0, false, NaN, 0n]) {
			if (mode === 'server') {
				assert.throws(() => new m.SvelteSet(v), TypeError, String(v));
			} else {
				assert.equal(new m.SvelteSet(v).size, 0, String(v));
			}
		}
	}
});
