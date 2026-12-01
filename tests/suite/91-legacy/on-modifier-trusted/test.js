import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.on.modifier.trusted'],
	description: 'The trusted modifier calls the handler only for events whose isTrusted is true (events dispatched by script are not)',
	kind: 'runtime',
	test({ target, assert, logs }) {
		target.querySelector('button').click();
		assert.deepEqual(logs, [false]);
	}
});
