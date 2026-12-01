import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.on.forward'],
	description: 'Forwarding an event for which the component has no listener does nothing',
	kind: 'runtime',
	test({ target, assert, logs }) {
		target.querySelector('button').click();
		assert.deepEqual(logs, []);
	}
});
