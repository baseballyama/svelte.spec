import { defineTest } from '#harness';

export default defineTest({
	spec: ['lib.reactivity.set.constructor'],
	description: 'In development mode the constructor of SvelteSet propagates the exception of new Set(iterable), also a value thrown by the iterator; the exception for an argument that is not iterable is a TypeError',
	kind: 'runtime',
	compileOptions: { dev: true },
	test({ module: m, assert }) {
		const thrown = { value: 'next' };
		const iterable = {
			[Symbol.iterator]: () => ({
				next() {
					throw thrown;
				}
			})
		};
		assert.throws(() => new m.SvelteSet(iterable), (e) => e === thrown);
		assert.throws(() => new m.SvelteSet(0), TypeError);
	}
});
