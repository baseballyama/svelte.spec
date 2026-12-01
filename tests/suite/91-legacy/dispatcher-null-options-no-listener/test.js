import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.dispatcher.options', 'legacy.dispatcher.result'],
	description: 'A dispatcher called with null options returns true without reading them when the event type has no listener',
	kind: 'runtime',
	test({ target, assert, logs }) {
		target.querySelector('button').click();
		assert.deepEqual(logs, [true]);
	}
});
