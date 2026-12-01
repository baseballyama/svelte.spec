import { defineTest } from '#harness';

export default defineTest({
	spec: ["html.placement.parent"],
	description: "Invalid nesting is rejected: table only allows caption, colgroup, tbody, thead, tfoot, style, script and template",
	kind: 'compile-error',
	error: { code: 'node_invalid_placement' }
});
