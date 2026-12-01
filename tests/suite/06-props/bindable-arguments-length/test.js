import { defineTest } from '#harness';

export default defineTest({
	spec: ['bindable.early.arguments'],
	description: '$bindable() with two arguments is rejected',
	kind: 'compile-error',
	error: { code: 'rune_invalid_arguments_length' }
});
