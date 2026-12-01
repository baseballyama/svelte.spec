import { defineTest } from '#harness';

export default defineTest({
	spec: ['scope.dollar.class-expression'],
	description: 'A class expression name that starts with $ is rejected with dollar_prefix_invalid where a reference with that name would be a store subscription',
	kind: 'compile-error',
	compileOptions: { runes: true },
	error: { code: 'dollar_prefix_invalid' }
});
