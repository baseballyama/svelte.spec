import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.descendant", "css.analysis.snippet"],
	description: "A render tag whose callee is not an identifier may render every snippet of the component",
	kind: 'compile',
	warnings: []
});
