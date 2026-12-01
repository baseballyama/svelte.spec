import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.early.duplicate'],
	description: 'bind:value and a value attribute on the same element are duplicates',
	kind: 'compile-error',
	error: { code: 'attribute_duplicate' }
});
