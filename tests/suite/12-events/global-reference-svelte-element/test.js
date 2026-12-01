import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.warn.global-reference'],
	description: 'The warning applies to event attributes of svelte:element',
	kind: 'compile-warning',
	compileOptions: { runes: true },
	warnings: ['attribute_global_event_reference']
});
