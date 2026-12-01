import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.not"],
	description: ":not(...) does not prevent a match and its arguments are not reported",
	kind: 'compile',
	warnings: []
});
