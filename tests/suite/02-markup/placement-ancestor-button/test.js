import { defineTest } from '#harness';

export default defineTest({
	spec: ["html.placement.ancestor"],
	description: "Invalid nesting is rejected: button cannot be a descendant of button",
	kind: 'compile-error',
	error: { code: 'node_invalid_placement' }
});
