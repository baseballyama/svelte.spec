import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.on.modifier.trusted'],
	description: 'The trusted modifier calls the handler for an event whose isTrusted is true (the change event that the host fires when a checkbox is activated)',
	kind: 'runtime',
	test({ target, assert, logs, window }) {
		const input = target.querySelector('input');
		input.click();
		assert.deepEqual(logs, [['trusted', true]]);
		input.dispatchEvent(new window.Event('change'));
		assert.deepEqual(logs, [['trusted', true]]);
	}
});
