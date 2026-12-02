import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.early.mixed'],
	description: 'An event attribute on svelte:element and an on: directive on a regular element are mixed_event_handler_syntaxes',
	kind: 'compile-error',
	compileOptions: { runes: false },
	error: { code: 'mixed_event_handler_syntaxes' }
});
