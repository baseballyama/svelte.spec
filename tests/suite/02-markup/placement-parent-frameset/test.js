import { defineTest } from '#harness';

export default defineTest({
	spec: ["html.placement.parent"],
	description: "Invalid nesting is rejected: frameset inside a div",
	kind: 'compile-error',
	error: { code: 'node_invalid_placement' }
});
