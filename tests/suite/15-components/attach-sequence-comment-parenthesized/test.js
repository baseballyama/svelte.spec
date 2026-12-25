import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.attr.sequence-expression.attach'],
	description: 'A { in a comment after the ( does not hide the parentheses of a sequence expression of an attach tag',
	kind: 'compile',
	compileOptions: { runes: true }
});
