import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.attr.sequence-expression.attach'],
	description: 'A ( in a comment does not parenthesize a sequence expression of an attach tag',
	kind: 'compile-error',
	compileOptions: { runes: true },
	error: { code: 'attribute_invalid_sequence_expression' }
});
