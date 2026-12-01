import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.api.handlers'],
	description: 'handlers returns a listener that calls each handler in order with the same this and event, stopping after one calls stopImmediatePropagation',
	kind: 'runtime',
	test({ target, assert, logs }) {
		target.querySelector('button').click();
		assert.deepEqual(logs, [['a', 'click', 'BUTTON'], 'b']);
	}
});
