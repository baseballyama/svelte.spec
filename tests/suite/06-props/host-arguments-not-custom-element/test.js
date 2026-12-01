import { defineTest } from '#harness';

export default defineTest({
	spec: ['host.early.arguments'],
	description: '$host() with an argument is rejected with rune_invalid_arguments even outside custom elements',
	kind: 'compile-error',
	error: { code: 'rune_invalid_arguments' }
});
