import { defineTest } from '#harness';

export default defineTest({
	spec: ['store.sub.scoped'],
	description: 'In legacy mode, a store subscription inside an arrow function whose parameter shadows the store is rejected, even when $user is also used unshadowed',
	kind: 'compile-error',
	error: { code: 'store_invalid_scoped_subscription' }
});
