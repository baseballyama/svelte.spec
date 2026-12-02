import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.on.mount-events'],
	description: 'The events option of hydrate provides listeners for component events dispatched by the hydrated component (hydrate mode only: the markup to hydrate is copied from a server-rendered instance)',
	kind: 'runtime',
	modes: ['hydrate'],
	test({ target, assert, logs, flushSync }) {
		flushSync();
		target.querySelectorAll('button')[1].click();
		assert.deepEqual(logs, [['ping', 'x']]);
	}
});
