import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.delegate.stop-managed'],
	description: 'When the delegation listener of the mount target runs a delegated handler that stops propagation, the managed listeners added to the target after it do not run. Client modes only: events are not dispatched on the server',
	kind: 'runtime',
	compileOptions: { runes: true },
	modes: ['client', 'hydrate'],

	async test({ target, assert, logs }) {
		const { on } = await import('svelte/events');
		const off = on(target, 'click', () => logs.push('target'));
		try {
			target.querySelector('button').click();
			assert.deepEqual(logs, ['button']);
		} finally {
			off();
		}
	}
});
