import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.early.duplicate'],
	description: 'An attribute followed by a bind directive of the same name is a duplicate',
	kind: 'compile-error',
	error: { code: 'attribute_duplicate' }
});
