import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.nesting"],
	description: "An explicit nesting selector stands for the parent selectors",
	kind: 'compile',
	warnings: []
});
