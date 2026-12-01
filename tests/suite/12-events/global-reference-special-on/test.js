import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.warn.global-reference'],
	description: 'On svelte:window, svelte:document and svelte:body the warning applies to an attribute named exactly on',
	kind: 'compile-warning',
	compileOptions: { runes: true },
	warnings: ['attribute_global_event_reference', 'attribute_global_event_reference', 'attribute_global_event_reference']
});
