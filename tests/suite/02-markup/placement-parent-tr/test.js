import { defineTest } from '#harness';

export default defineTest({
	spec: ["html.placement.parent"],
	description: "Invalid nesting is rejected: tr outside a table section",
	kind: 'compile-error',
	error: { code: 'node_invalid_placement' }
});
