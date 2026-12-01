import { defineTest } from '#harness';

export default defineTest({
	spec: ['scope.dollar.class-expression'],
	description: 'A class expression name that starts with $ is rejected with store_invalid_subscription in the module script',
	kind: 'compile-error',
	compileOptions: { runes: true },
	error: { code: 'store_invalid_subscription' }
});
