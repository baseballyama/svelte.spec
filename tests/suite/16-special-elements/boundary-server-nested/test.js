import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.server.no-failed', 'svelte-boundary.server.nested'],
	description: 'On the server, an exception in a boundary without a failed snippet is handled by the nearest enclosing boundary that has one',
	kind: 'ssr',
	html: '<div><p>outer failed T x</p></div>',
	testServer({ logs, assert }) {
		assert.deepEqual(logs, []);
	}
});
