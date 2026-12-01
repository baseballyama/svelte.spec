import { defineTest } from '#harness';

export default defineTest({
	spec: ["html.placement.ancestor"],
	description: "Invalid nesting is rejected: optgroup cannot be a descendant of optgroup",
	kind: 'compile-error',
	error: { code: 'node_invalid_placement' }
});
