import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.class-dynamic"],
	description: "The possible values of a class attribute with a conditional expression are analyzed",
	kind: 'compile-warning',
	warnings: ["css_unused_selector"]
});
