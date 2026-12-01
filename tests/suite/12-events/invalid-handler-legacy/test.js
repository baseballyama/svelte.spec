import { defineTest } from '#harness';

export default defineTest({
	spec: ["event.early.invalid-handler"],
	description: "The early error also applies in legacy mode",
	kind: 'compile-error',
	error: { code: 'attribute_invalid_event_handler' }
});
