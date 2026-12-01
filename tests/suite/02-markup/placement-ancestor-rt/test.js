import { defineTest } from '#harness';

export default defineTest({
	spec: ["html.placement.ancestor"],
	description: "Invalid nesting is rejected: rp cannot be a descendant of rt",
	kind: 'compile-error',
	error: { code: 'node_invalid_placement' }
});
