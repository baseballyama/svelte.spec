import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.early.arguments'],
	description: '$props() with an argument is rejected',
	kind: 'compile-error',
	error: { code: 'rune_invalid_arguments' }
});
