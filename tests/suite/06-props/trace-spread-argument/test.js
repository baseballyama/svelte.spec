import { defineTest } from '#harness';

export default defineTest({
	spec: ['inspect.trace.early.arguments'],
	description: '$inspect.trace() with a spread argument is rejected',
	kind: 'compile-error',
	error: { code: 'rune_invalid_spread' }
});
