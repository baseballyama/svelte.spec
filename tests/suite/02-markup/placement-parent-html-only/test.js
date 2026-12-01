import { defineTest } from '#harness';

export default defineTest({
	spec: ["html.placement.parent"],
	description: "Invalid nesting is rejected: html only allows head, body and frameset",
	kind: 'compile-error',
	error: { code: 'node_invalid_placement' }
});
