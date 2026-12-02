import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.dispatcher.result'],
	description: 'A dispatcher returns true for a cancelable event whose listeners do not call preventDefault, and for a non-cancelable event whose listener calls it',
	kind: 'runtime',
	test({ target, assert, logs }) {
		target.querySelector('button').click();
		assert.deepEqual(logs, [[true, true]]);
	}
});
