import { defineTest } from '#harness';

export default defineTest({
	spec: ["event.early.mixed"],
	description: "An attribute named exactly on with an expression value counts as an event attribute",
	kind: 'compile-error',
	error: { code: 'mixed_event_handler_syntaxes' }
});
