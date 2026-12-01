import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.attr.sequence-expression.attach'],
	description: 'In legacy mode too, an unparenthesized sequence expression is not allowed in an attachment on a component',
	kind: 'compile-error',
	compileOptions: { runes: false },
	error: { code: 'attribute_invalid_sequence_expression' }
});
