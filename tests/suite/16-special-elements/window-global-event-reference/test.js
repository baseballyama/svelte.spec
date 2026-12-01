import { defineTest } from '#harness';

export default defineTest({
	spec: ["event.warn.global-reference"],
	description: "The shorthand {onresize} without a declaration on svelte:window refers to a global",
	kind: 'compile-warning',
	warnings: ["attribute_global_event_reference"]
});
