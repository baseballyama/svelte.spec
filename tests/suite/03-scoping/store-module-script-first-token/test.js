import { defineTest } from '#harness';

export default defineTest({
	spec: ['store.sub.module-script'],
	description: 'A store subscription that is the first token of the module script is rejected like any other',
	kind: 'compile-error',
	error: { code: 'store_invalid_subscription' }
});
