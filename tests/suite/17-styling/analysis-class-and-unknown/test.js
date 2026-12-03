import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.class-dynamic"],
	description: "Gather step 3 outside an array: for a && b with an unknown left operand, the strings '', 'false', 'NaN' and '0' are possible values besides those of b, so .y, .false, .NaN and .\\30 (the class 0) are used and only .z is reported",
	kind: 'compile-warning',
	warnings: ["css_unused_selector"]
});
