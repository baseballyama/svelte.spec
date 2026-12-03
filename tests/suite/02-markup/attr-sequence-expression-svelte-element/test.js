import { defineTest } from '#harness';

export default defineTest({
	spec: ['attr.sequence-expression'],
	description: 'In runes mode, an unparenthesized sequence expression as the value of an attribute of svelte:element is rejected',
	kind: 'compile-error',
	error: { code: 'attribute_invalid_sequence_expression' }
});
