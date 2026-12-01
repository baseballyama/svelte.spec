import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.attr.sequence-expression'],
	description: 'In runes mode an unquoted attribute value of a component must consist of a single chunk',
	kind: 'compile-error',
	error: { code: 'attribute_unquoted_sequence' }
});
