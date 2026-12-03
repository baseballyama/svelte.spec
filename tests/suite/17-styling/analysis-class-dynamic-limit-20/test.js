import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.class-dynamic"],
	description: "A class attribute whose single expression has exactly 20 possible values keeps known possible values (PossibleAttributeValues step 2.e does not bail out at 20): .c1 and .c20 are used, .zzz is reported as unused",
	kind: 'compile-warning',
	warnings: ["css_unused_selector"]
});
