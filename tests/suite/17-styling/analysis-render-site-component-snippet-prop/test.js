import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.descendant", "css.analysis.snippet"],
	description: "A component may render the snippets passed to it as identifier attributes, and no other snippet of the component",
	kind: 'compile-warning',
	warnings: ['css_unused_selector']
});
