import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.descendant", "css.analysis.snippet"],
	description: "A render tag whose callee is a prop renders no snippet of the component",
	kind: 'compile-warning',
	warnings: ['css_unused_selector']
});
