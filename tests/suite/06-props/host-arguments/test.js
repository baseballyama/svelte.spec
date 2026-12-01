import { defineTest } from '#harness';

export default defineTest({
	spec: ['host.early.arguments'],
	description: '$host() with an argument is rejected',
	kind: 'compile-error',
	compileOptions: { customElement: true },
	error: { code: 'rune_invalid_arguments' }
});
