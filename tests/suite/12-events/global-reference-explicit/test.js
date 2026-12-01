import { defineTest } from '#harness';

export default defineTest({
	spec: ["event.warn.global-reference"],
	description: "onkeydown={onkeydown} without a declaration warns, also when parenthesized",
	kind: 'compile-warning',
	warnings: ["attribute_global_event_reference","attribute_global_event_reference"]
});
