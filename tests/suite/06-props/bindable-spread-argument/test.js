import { defineTest } from '#harness';

export default defineTest({
	spec: ['bindable.early.arguments'],
	description: '$bindable() with a spread argument is rejected',
	kind: 'compile-error',
	error: { code: 'rune_invalid_spread' }
});
