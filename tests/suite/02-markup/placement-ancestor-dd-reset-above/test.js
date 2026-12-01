import { defineTest } from '#harness';

export default defineTest({
	spec: ["html.placement.ancestor"],
	description: "Invalid nesting is rejected: a reset ancestor above the checked dd ancestor does not reset it",
	kind: 'compile-error',
	error: { code: 'node_invalid_placement' }
});
