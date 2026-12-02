import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.api.handlers'],
	description: 'handlers skips null and undefined entries and calls each function with the this value and the event',
	kind: 'runtime',
	test({ target, assert, logs }) {
		target.querySelector('button').click();
		assert.deepEqual(logs, [['first', 'BUTTON', 'click'], ['second', 'BUTTON']]);
	}
});
