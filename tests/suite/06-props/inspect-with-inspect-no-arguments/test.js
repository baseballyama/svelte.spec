import { defineTest } from '#harness';

export default defineTest({
	spec: ['inspect.early.arguments'],
	description: '$inspect().with(fn) without inspected values is rejected',
	kind: 'compile-error',
	error: { code: 'rune_invalid_arguments_length' }
});
