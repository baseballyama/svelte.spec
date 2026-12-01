import { defineTest } from '#harness';

export default defineTest({
	spec: ["event.early.mixed"],
	description: "An on: directive on svelte:element counts for mixed_event_handler_syntaxes",
	kind: 'compile-error',
	error: { code: 'mixed_event_handler_syntaxes' }
});
