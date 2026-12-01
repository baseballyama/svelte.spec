import { defineTest } from '#harness';

export default defineTest({
	spec: ['lib.reactivity.set.constructor'],
	description: 'new SvelteSet throws a TypeError for truthy and falsy non-iterable arguments (development mode)',
	kind: 'runtime',
	compileOptions: { dev: true },

	test({ module: m, assert }) {
		for (const v of [5, {}, 0, false, NaN, 0n]) {
			assert.throws(() => new m.SvelteSet(v), TypeError, String(v));
		}
	}
});
