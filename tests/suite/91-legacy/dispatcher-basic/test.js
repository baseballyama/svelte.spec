import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.dispatcher.dispatch', 'legacy.on.component'],
	description: 'A dispatcher calls each listener of the component for the event, in order, with a non-bubbling, non-cancelable CustomEvent carrying the detail',
	kind: 'runtime',
	test({ target, assert, logs }) {
		target.querySelector('button').click();
		assert.deepEqual(logs, [[true, 'message', 'hi', false, false], 'second', ['returned', true]]);
	}
});
