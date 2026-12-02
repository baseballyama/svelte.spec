import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.warn.global-reference'],
	description: 'The warning applies to capture-suffixed and custom event attribute names whose identifier is not declared',
	kind: 'compile-warning',
	compileOptions: { runes: true },
	warnings: ['attribute_global_event_reference', 'attribute_global_event_reference']
});
