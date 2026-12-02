import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.class-dynamic","css.unused.warning"],
	description: "A conditional expression after text in a class attribute (ported from the reference test css/unused-selector-ternary-concat)",
	kind: 'compile-warning',
	warnings: ["css_unused_selector"]
});
