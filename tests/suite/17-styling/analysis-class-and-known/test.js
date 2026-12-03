import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.class-dynamic"],
	description: "Gather step 3 outside an array with a known left operand: the possible values are those of b plus the empty string if the left operand can be empty, so .n and .o are used, and .m, .false and .NaN are reported as unused",
	kind: 'compile-warning',
	warnings: ["css_unused_selector", "css_unused_selector", "css_unused_selector"]
});
