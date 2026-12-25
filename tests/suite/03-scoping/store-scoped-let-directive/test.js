import { defineTest } from '#harness';

export default defineTest({
	spec: ['store.sub.scoped'],
	description:
		'A let: directive of a component shadows a store name directly in the default slot content (expected failure: the reference accepts it there, and rejects it inside an element of the content)',
	kind: 'compile-error',
	error: { code: 'store_invalid_scoped_subscription' }
});
