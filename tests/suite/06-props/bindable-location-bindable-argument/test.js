import { defineTest } from '#harness';

export default defineTest({
	spec: ['bindable.early.location'],
	description: '$bindable() as the argument of another $bindable call is rejected',
	kind: 'compile-error',
	error: { code: 'bindable_invalid_location' }
});
