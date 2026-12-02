import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.onerror', 'svelte-boundary.failed'],
	description: 'onerror receives a thrown non-Error value as is; when onerror destroys the boundary (by changing state that removes it), the failed snippet is not rendered (client only: the server has no transformError)',
	kind: 'runtime',
	modes: ['client'],
	test({ target, flushSync, assert }) {
		flushSync();
		assert.htmlEqual(target.innerHTML, '<p>caught error: child error</p>');
	}
});
