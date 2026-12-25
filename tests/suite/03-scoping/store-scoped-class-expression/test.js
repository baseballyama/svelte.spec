import { defineTest } from '#harness';

export default defineTest({
	spec: ['store.sub.scoped'],
	description: 'The name of a class expression is a local binding: it is not a store of the component',
	kind: 'compile-error',
	error: { code: 'store_invalid_scoped_subscription' }
});
