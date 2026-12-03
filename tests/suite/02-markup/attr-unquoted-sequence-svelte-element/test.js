import { defineTest } from '#harness';

export default defineTest({
	spec: ['attr.unquoted-sequence'],
	description: 'In runes mode, an unquoted attribute value of svelte:element with more than one chunk is rejected',
	kind: 'compile-error',
	error: { code: 'attribute_unquoted_sequence' }
});
