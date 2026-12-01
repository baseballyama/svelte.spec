import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.server.failed'],
	description: 'With transformError, server rendering replaces the content by the failed snippet with the transformed error and a no-op reset; onerror is not called',
	kind: 'ssr',
	html: '<div><p>before</p><p>T x function undefined</p></div>',
	testServer({ logs, assert }) {
		assert.deepEqual(logs, []);
	}
});
