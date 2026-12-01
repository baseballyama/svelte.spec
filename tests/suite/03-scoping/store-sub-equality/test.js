import { defineTest } from '#harness';

export default defineTest({
	spec: ['store.sub.equality'],
	description: 'The subscriber compares values with SafeEquals: the same object again is a change, the same primitive or NaN again is not. Server mode is omitted because effects do not run there',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { runes: true },

	test({ target, assert, logs, flushSync }) {
		const [obj, prim, nan] = target.querySelectorAll('button');
		assert.deepEqual(logs, [['obj', 1], ['prim', 1]]);
		obj.click();
		flushSync();
		assert.deepEqual(logs, [['obj', 1], ['prim', 1], ['obj', 1]]);
		prim.click();
		flushSync();
		assert.deepEqual(logs, [['obj', 1], ['prim', 1], ['obj', 1]]);
		nan.click();
		flushSync();
		nan.click();
		flushSync();
		assert.deepEqual(logs, [['obj', 1], ['prim', 1], ['obj', 1], ['prim', NaN]]);
	}
});
