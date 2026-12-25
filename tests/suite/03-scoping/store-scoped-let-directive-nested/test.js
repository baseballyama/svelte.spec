import { defineTest } from '#harness';

export default defineTest({
	spec: ['store.sub.scoped'],
	description:
		'A let: directive of a component shadows a store name inside an element of the default slot content',
	kind: 'compile-error',
	error: { code: 'store_invalid_scoped_subscription' }
});
