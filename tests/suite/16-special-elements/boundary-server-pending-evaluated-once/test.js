import { defineTest } from '#harness';

export default defineTest({
	spec: ['ssr.single-pass', 'svelte-boundary.server.pending'],
	description: 'Server rendering evaluates the expression of the pending attribute of a boundary once',
	kind: 'ssr',
	html: '<p>loading</p>',
	testServer({ logs, assert }) {
		assert.deepEqual(logs, ['pending']);
	}
});
