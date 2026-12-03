import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.class-dynamic"],
	description: "Gather step 4: when either operand of || or ?? has unknown possible values, the result is unknown, so .anything might match and is not reported",
	kind: 'compile',
	warnings: []
});
