import { defineTest } from '#harness';

export default defineTest({
	spec: ['bindable.early.location'],
	description: '$bindable() as a default in a pattern not initialized with $props() is rejected',
	kind: 'compile-error',
	error: { code: 'bindable_invalid_location' }
});
