import { defineTest } from '#harness';

export default defineTest({
	spec: ['effect.arguments'],
	description: '$effect without an argument in a function inside an each context pattern',
	kind: 'compile-error',
	error: { code: 'rune_invalid_arguments_length' }
});
