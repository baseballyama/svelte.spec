import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.server.pending'],
	description: 'Server rendering of a boundary with a pending attribute outputs the pending snippet without evaluating the content',
	kind: 'ssr',
	html: '<p>loading</p>',
	testServer({ logs, assert }) {
		assert.deepEqual(logs, []);
	}
});
