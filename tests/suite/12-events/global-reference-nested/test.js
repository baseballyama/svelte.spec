import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.warn.global-reference'],
	description: 'The warning applies to event attributes nested inside each, if and snippet blocks when no declaration is in scope',
	kind: 'compile-warning',
	compileOptions: { runes: true },
	warnings: ['attribute_global_event_reference', 'attribute_global_event_reference']
});
