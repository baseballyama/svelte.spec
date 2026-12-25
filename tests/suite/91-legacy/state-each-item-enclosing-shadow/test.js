import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.state.each-item-enclosing'],
	description: 'The collection of an enclosing each block is invalidated when a context binding has its name',
	kind: 'runtime',
	test({ target, assert, flushSync, logs }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, [1, 2]);
	}
});
