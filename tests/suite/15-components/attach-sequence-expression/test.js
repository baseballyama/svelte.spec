import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.attr.sequence-expression.attach'],
	description: 'In runes mode an unparenthesized sequence expression is not allowed in an attachment on a component',
	kind: 'compile-error',
	error: { code: 'attribute_invalid_sequence_expression' }
});
