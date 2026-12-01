import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.warn.global-reference'],
	description: 'No attribute_global_event_reference warning when the identifier resolves to a declaration introduced by a template construct (each item, each index, snippet parameter, @const) or by the module script',
	kind: 'compile',
	compileOptions: { runes: true },
	warnings: []
});
