import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.failed-throws'],
	description: 'An error thrown while rendering the failed snippet is handled by the enclosing boundary (client only)',
	kind: 'runtime',
	modes: ['client'],
	html: '<p>outer failed: in failed</p>',
	test({ logs, assert }) {
		assert.deepEqual(logs, ['inner boom', 'outer in failed']);
	}
});
