import { defineTest } from '#harness';

export default defineTest({
	spec: ['bindable.early.location'],
	description: '$bindable() in a pattern destructuring the identifier-form props binding (not a $props() call) is rejected',
	kind: 'compile-error',
	error: { code: 'bindable_invalid_location' }
});
