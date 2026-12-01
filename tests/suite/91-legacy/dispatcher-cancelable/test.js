import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.dispatcher.result'],
	description: 'dispatch returns false when the event is cancelable and a listener called preventDefault, and true otherwise, including when there is no listener',
	kind: 'runtime',
	test({ target, assert, logs }) {
		target.querySelector('button').click();
		assert.deepEqual(logs, [[false, true, true]]);
	}
});
