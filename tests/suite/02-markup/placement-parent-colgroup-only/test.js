import { defineTest } from '#harness';

export default defineTest({
	spec: ["html.placement.parent"],
	description: "Invalid nesting is rejected: colgroup only allows col and template",
	kind: 'compile-error',
	error: { code: 'node_invalid_placement' }
});
