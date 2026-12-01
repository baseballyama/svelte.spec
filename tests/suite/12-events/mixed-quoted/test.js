import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.early.mixed', 'event.attr.quoted'],
	description: 'A quoted single-expression event attribute counts for mixed_event_handler_syntaxes',
	kind: 'compile-error',
	compileOptions: { runes: false },
	error: { code: 'mixed_event_handler_syntaxes' }
});
