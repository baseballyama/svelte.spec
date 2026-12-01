import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.early.duplicate'],
	description: 'Two bind directives with the same name are duplicates',
	kind: 'compile-error',
	error: { code: 'attribute_duplicate' }
});
