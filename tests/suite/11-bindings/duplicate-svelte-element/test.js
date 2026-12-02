import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.early.duplicate'],
	description: 'Two bind directives with the same binding name on svelte:element are rejected',
	kind: 'compile-error',
	error: { code: 'attribute_duplicate' }
});
