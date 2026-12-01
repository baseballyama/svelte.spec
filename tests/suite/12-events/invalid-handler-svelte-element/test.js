import { defineTest } from '#harness';

export default defineTest({
	spec: ["event.early.invalid-handler"],
	description: "svelte:element event attributes must also have an expression value",
	kind: 'compile-error',
	error: { code: 'attribute_invalid_event_handler' }
});
