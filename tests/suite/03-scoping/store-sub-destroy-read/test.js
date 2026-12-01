import { defineTest } from '#harness';

export default defineTest({
	spec: ['store.sub.destroyed'],
	description: 'While a component is destroyed, a store subscription reads the current value of the store and assignments still call set. Server mode is omitted because nothing is destroyed there',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { runes: true },

	test({ target, assert, logs, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, [0, 1]);
	}
});
