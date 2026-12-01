import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.sibling"],
	description: "Elements in if blocks may be siblings",
	kind: 'compile-warning',
	warnings: ["css_unused_selector"]
});
