import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.managed.pointer-timing', 'event.attach.teardown-media'],
	description: 'Managed listeners for wheel and pointerdown, added by on() or by svelte:document event attributes of a component that is unmounted synchronously after mount, never receive events (ported from runtime-runes/event-cleanup-before-attachment)',
	kind: 'runtime',
	compileOptions: { runes: true },
	modes: ['client', 'hydrate'],
	async test({ assert, logs }) {
		await new Promise((resolve) => setTimeout(resolve));
		assert.deepEqual(logs, ['dispatched']);
	}
});
