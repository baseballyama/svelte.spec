import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.dispatcher.dispatch'],
	description: 'An exception thrown by a component event listener propagates to the caller of the dispatcher, and the later listeners are not called',
	kind: 'runtime',
	test({ target, assert, logs }) {
		target.querySelector('button').click();
		assert.deepEqual(logs, [['caught', 'boom']]);
	}
});
