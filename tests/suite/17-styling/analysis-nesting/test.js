import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.nesting"],
	description: "A nested selector is matched as a descendant of the parent rule; & stands for the parent",
	kind: 'compile-warning',
	warnings: ["css_unused_selector","css_unused_selector"]
});
