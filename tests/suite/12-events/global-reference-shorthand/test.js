import { defineTest } from '#harness';

export default defineTest({
	spec: ["event.warn.global-reference","event.attr.shorthand"],
	description: "The shorthand {onclick} without a declaration warns",
	kind: 'compile-warning',
	warnings: ["attribute_global_event_reference"]
});
