import { defineTest } from '#harness';

export default defineTest({
	spec: ['bindable.early.location'],
	description: '$bindable() as a plain variable initializer is rejected',
	kind: 'compile-error',
	error: { code: 'bindable_invalid_location' }
});
