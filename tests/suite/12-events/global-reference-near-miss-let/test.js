import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.warn.global-reference'],
	description: 'No attribute_global_event_reference warning when the identifier resolves to a declaration introduced by a let: directive (legacy mode, where let: is used)',
	kind: 'compile',
	compileOptions: { runes: false },
	warnings: []
});
