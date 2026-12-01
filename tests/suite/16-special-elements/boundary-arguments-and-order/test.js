import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.onerror', 'svelte-boundary.failed'],
	description: 'onerror receives the error and reset, then the failed snippet is rendered with the same arguments (client only)',
	kind: 'runtime',
	modes: ['client'],
	html: '<p>failed</p>',
	test({ logs, assert }) {
		assert.deepEqual(logs, [
			['onerror', true, 'function', 2],
			['failed', true, 'function']
		]);
	}
});
