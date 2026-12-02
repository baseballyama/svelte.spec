import { defineTest } from '#harness';

export default defineTest({
	spec: ['store.sub.scoped'],
	description: 'In legacy mode, an each item cannot be subscribed',
	kind: 'compile-error',
	error: { code: 'store_invalid_scoped_subscription' }
});
