import { defineTest } from '#harness';

export default defineTest({
	spec: ["html.placement.ancestor"],
	description: "Invalid nesting is rejected: option cannot be a descendant of option",
	kind: 'compile-error',
	error: { code: 'node_invalid_placement' }
});
