import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.on.forward', 'legacy.on.modifier.prevent-default'],
	description: 'Modifiers apply to a forwarding on: directive: the forwarded event has had preventDefault called (ported from runtime-legacy/event-handler-modifier-bubble)',
	kind: 'runtime',
	test({ target, assert, logs, window }) {
		target.querySelector('button').dispatchEvent(new window.MouseEvent('click', { bubbles: true, cancelable: true }));
		assert.deepEqual(logs, [['prevented', true]]);
	}
});
