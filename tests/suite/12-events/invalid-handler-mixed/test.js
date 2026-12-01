import { defineTest } from '#harness';

export default defineTest({
	spec: ["event.early.invalid-handler"],
	description: "An event attribute whose quoted value mixes text and an expression is rejected",
	kind: 'compile-error',
	error: { code: 'attribute_invalid_event_handler' }
});
