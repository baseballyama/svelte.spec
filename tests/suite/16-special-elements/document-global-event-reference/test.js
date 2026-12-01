import { defineTest } from '#harness';

export default defineTest({
	spec: ["event.warn.global-reference"],
	description: "The shorthand on svelte:document warns",
	kind: 'compile-warning',
	warnings: ["attribute_global_event_reference"]
});
