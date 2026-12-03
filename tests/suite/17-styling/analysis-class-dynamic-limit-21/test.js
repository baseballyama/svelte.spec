import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.class-dynamic"],
	description: "A class attribute whose single expression has 21 possible values has unknown possible values (PossibleAttributeValues step 2.e), so every class selector, .zzz included, might match and none is reported",
	kind: 'compile',
	warnings: []
});
