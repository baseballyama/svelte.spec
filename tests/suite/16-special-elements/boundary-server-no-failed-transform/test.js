import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.server.no-failed'],
	description: 'With transformError, an exception in a boundary that has onerror but no failed snippet still propagates out of render, and onerror is not called',
	kind: 'ssr',
	html: '<p>threw component error</p>',
	testServer({ logs, assert }) {
		assert.deepEqual(logs, []);
	}
});
