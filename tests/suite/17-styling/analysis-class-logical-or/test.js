import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.class-dynamic"],
	description: "Gather step 4: the possible values of a || b and a ?? b are the union of the possible values of both operands, even when the left operand is a truthy literal; .z and .false are reported as unused",
	kind: 'compile-warning',
	warnings: ["css_unused_selector", "css_unused_selector"]
});
