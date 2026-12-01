import { defineTest } from '#harness';

export default defineTest({
	spec: ["event.early.mixed"],
	description: "An event attribute and an on: directive on different elements of one component are rejected",
	kind: 'compile-error',
	error: { code: 'mixed_event_handler_syntaxes' }
});
