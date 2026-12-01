import { defineTest } from '#harness';

export default defineTest({
	spec: ['inspect.with.early.arguments'],
	description: '$inspect(...).with() with two arguments is rejected',
	kind: 'compile-error',
	error: { code: 'rune_invalid_arguments_length' }
});
