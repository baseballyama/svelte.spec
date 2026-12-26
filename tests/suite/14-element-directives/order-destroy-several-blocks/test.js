import { defineTest } from '#harness';

export default defineTest({
	spec: ['use.order.destroy'],
	description: 'When several blocks remove elements in one flush, the functions for the elements of one block are called in document order, and the blocks remove in the order in which they run: the each block removes its item before the if block of an earlier item removes its content',
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	test({ target, assert, flushSync, logs }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['i 2', 'div 2', 'i 1']);
	}
});
