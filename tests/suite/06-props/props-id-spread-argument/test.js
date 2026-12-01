import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.id.early.arguments'],
	description: '$props.id() with a spread argument is rejected',
	kind: 'compile-error',
	error: { code: 'rune_invalid_spread' }
});
