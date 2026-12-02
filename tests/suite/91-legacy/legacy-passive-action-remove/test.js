import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.api.passive'],
	description: 'The passive action adds a passive listener (preventDefault has no effect) and removes it when the action is destroyed',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync, logs, window }) {
		const div = target.querySelector('div');
		const event = new window.WheelEvent('wheel', { cancelable: true });
		div.dispatchEvent(event);
		assert.equal(event.defaultPrevented, false);
		assert.deepEqual(logs, ['wheel']);
		target.querySelector('button').click();
		flushSync();
		div.dispatchEvent(new window.WheelEvent('wheel', { cancelable: true }));
		assert.deepEqual(logs, ['wheel']);
	}
});
