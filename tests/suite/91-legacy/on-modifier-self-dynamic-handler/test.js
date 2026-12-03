import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.on.modifier.self'],
	description: 'self with a handler expression that is a reassigned binding ignores events whose target is a descendant and calls the handler for events targeting the element (ported from runtime-legacy/event-handler-dynamic-modifier-self)',
	kind: 'runtime',
	test({ target, assert, logs }) {
		target.querySelector('button').click();
		assert.deepEqual(logs, []);
		target.querySelector('div').click();
		assert.deepEqual(logs, [['self', 'DIV']]);
	}
});
