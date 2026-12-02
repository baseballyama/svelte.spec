import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.on.forward', 'legacy.slot.fallback'],
	description: 'A forwarding on: directive in the fallback content of a slot is not rendered when the slot is filled, and forwards to the enclosing component when it is (ported from runtime-legacy/component-slot-used-with-default-event)',
	kind: 'runtime',
	html: '<p>Hello</p><p><button>fallback</button></p>',
	test({ target, assert, logs }) {
		target.querySelector('button').click();
		assert.deepEqual(logs, ['forwarded']);
	}
});
