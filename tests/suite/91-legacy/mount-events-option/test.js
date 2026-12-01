import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.on.mount-events'],
	description: 'The events option of mount provides listeners for component events dispatched by the mounted component',
	kind: 'runtime',
	modes: ['client'],
	test({ target, assert, logs, flushSync }) {
		flushSync();
		target.querySelector('button').click();
		assert.deepEqual(logs, [['ping', 'x']]);
	}
});
