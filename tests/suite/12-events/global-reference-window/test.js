import { defineTest } from '#harness';

export default defineTest({
	spec: ["event.warn.global-reference"],
	description: "The warning applies to svelte:window and svelte:document",
	kind: 'compile-warning',
	warnings: ["attribute_global_event_reference","attribute_global_event_reference"]
});
