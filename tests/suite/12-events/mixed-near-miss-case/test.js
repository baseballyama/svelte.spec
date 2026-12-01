import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.early.mixed', 'event.attr.case-sensitive'],
	description: 'An attribute whose name starts with On is not an event attribute and does not count for mixed_event_handler_syntaxes',
	kind: 'compile',
	compileOptions: { runes: false },
	warnings: []
});
