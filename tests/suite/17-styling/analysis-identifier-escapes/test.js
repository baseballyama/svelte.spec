import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.class-static", "css.analysis.escapes"],
	description: "Class selectors are compared by the value of their identifier: a non-hexadecimal escape stands for the escaped character and a hexadecimal escape (with its trailing white space) for the code point",
	kind: 'compile-warning',
	warnings: ['css_unused_selector']
});
