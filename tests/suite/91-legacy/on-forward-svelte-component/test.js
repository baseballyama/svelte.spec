import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.on.forward-component'],
	description: 'A forwarding on: directive on svelte:component forwards the component events of the dynamic instance (ported from runtime-legacy/event-handler-shorthand-dynamic-component)',
	kind: 'runtime',
	test({ target, assert, logs }) {
		target.querySelector('button').click();
		assert.deepEqual(logs, [42]);
	}
});
