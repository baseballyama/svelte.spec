import { defineTest } from '#harness';

export default defineTest({
	spec: ['store.sub.scoped'],
	description: 'The shadowed store subscription is rejected whichever reference comes first in source order',
	kind: 'compile-error',
	error: { code: 'store_invalid_scoped_subscription' }
});
