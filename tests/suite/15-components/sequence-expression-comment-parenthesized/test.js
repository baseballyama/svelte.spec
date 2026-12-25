import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.attr.sequence-expression'],
	description: 'A { in a comment after the ( does not hide the parentheses of a sequence expression',
	kind: 'compile',
	compileOptions: { runes: true }
});
