import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.early.mixed'],
	description: 'The mixed syntaxes error applies when the event attribute is inside a snippet and the on: directive inside each and if blocks',
	kind: 'compile-error',
	compileOptions: { runes: false },
	error: { code: 'mixed_event_handler_syntaxes' }
});
