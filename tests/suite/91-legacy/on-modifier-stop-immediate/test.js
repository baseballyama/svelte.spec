import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.on.modifier.stop-immediate-propagation'],
	description: 'The stopImmediatePropagation modifier prevents later listeners on the same element from running',
	kind: 'runtime',
	test({ target, assert, logs }) {
		target.querySelector('button').click();
		assert.deepEqual(logs, ['first']);
	}
});
