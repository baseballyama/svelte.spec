import { defineTest } from '#harness';

export default defineTest({
	spec: ["html.placement.parent"],
	description: "Invalid nesting is rejected: head only allows its metadata children",
	kind: 'compile-error',
	error: { code: 'node_invalid_placement' }
});
