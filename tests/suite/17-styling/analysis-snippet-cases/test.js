import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.snippet","css.analysis.descendant","css.unused.warning"],
	description: "Elements of snippets have the ancestors of their render sites (ported from the reference test css/snippets)",
	kind: 'compile-warning',
	warnings: ["css_unused_selector","css_unused_selector"]
});
