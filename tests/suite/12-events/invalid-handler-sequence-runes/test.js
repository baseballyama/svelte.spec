import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.early.invalid-handler', 'attr.sequence-expression'],
	description: 'In runes mode an unparenthesized sequence expression as handler expression is attribute_invalid_sequence_expression',
	kind: 'compile-error',
	compileOptions: { runes: true },
	error: { code: 'attribute_invalid_sequence_expression' }
});
