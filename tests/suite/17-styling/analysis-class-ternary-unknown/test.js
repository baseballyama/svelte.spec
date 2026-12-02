import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.class-dynamic"],
	description: "A conditional expression with an identifier branch has unknown classes (ported from the reference test css/unused-selector-ternary-bailed)",
	kind: 'compile',
	warnings: []
});
