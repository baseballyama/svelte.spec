import { defineTest } from '#harness';

export default defineTest({
	spec: ['css.analysis.class-dynamic', 'css.analysis.class-static'],
	description: 'The text after an expression whose value can be white space is a possible class of its own; the joined text without the white space is not',
	kind: 'compile-warning',
	warnings: ['css_unused_selector']
});
