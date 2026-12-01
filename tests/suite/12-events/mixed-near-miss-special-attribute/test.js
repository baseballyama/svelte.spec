import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.early.mixed'],
	description: 'Event attributes of svelte:window, svelte:body and svelte:document together with an on: directive on an element are not mixed_event_handler_syntaxes',
	kind: 'compile',
	compileOptions: { runes: false },
	warnings: []
});
