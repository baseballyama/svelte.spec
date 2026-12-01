import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.early.spread'],
	description: '$props() with a spread argument is rejected',
	kind: 'compile-error',
	error: { code: 'rune_invalid_spread' }
});
