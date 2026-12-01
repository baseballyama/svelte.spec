import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.attr.sequence-expression'],
	description: 'In runes mode an unparenthesized sequence expression is not allowed in a quoted attribute value of a component',
	kind: 'compile-error',
	error: { code: 'attribute_invalid_sequence_expression' }
});
