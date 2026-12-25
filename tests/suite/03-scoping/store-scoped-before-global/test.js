import { defineTest } from '#harness';

export default defineTest({
	spec: ['store.sub.scoped', 'store.sub.global'],
	description:
		'When a store name is not declared at the top level and is shadowed at one of the references, the error for the shadowed reference is reported',
	kind: 'compile-error',
	error: { code: 'store_invalid_scoped_subscription' }
});
