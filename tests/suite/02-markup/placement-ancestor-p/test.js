import { defineTest } from '#harness';

export default defineTest({
	spec: ["html.placement.ancestor"],
	description: "Invalid nesting is rejected: div cannot be a descendant of p",
	kind: 'compile-error',
	error: { code: 'node_invalid_placement' }
});
