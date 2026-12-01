import { defineTest } from '#harness';

export default defineTest({
	spec: ["html.placement.parent"],
	description: "Invalid nesting is rejected: tr only allows th, td, style, script and template",
	kind: 'compile-error',
	error: { code: 'node_invalid_placement' }
});
