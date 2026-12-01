import { defineTest } from '#harness';

export default defineTest({
	spec: ['host.early.arguments'],
	description: '$host() with a spread argument is rejected',
	kind: 'compile-error',
	compileOptions: { customElement: true },
	error: { code: 'rune_invalid_spread' }
});
