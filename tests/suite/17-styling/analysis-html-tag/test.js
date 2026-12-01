import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.html-tag"],
	description: "Elements created by {@html} are not analyzed",
	kind: 'compile-warning',
	warnings: ["css_unused_selector"]
});
