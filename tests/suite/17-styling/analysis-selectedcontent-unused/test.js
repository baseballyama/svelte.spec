import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.descendant"],
	description: "An element that is not inside an option of the select is not a descendant of selectedcontent",
	kind: 'compile-warning',
	warnings: ['css_unused_selector']
});
