import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.onerror-throws'],
	description: 'An error thrown by onerror is handled by the enclosing boundary; the inner failed snippet is not rendered (client only)',
	kind: 'runtime',
	modes: ['client'],
	html: '<p>outer failed: rethrown boom</p>',
	test({ logs, assert }) {
		assert.deepEqual(logs, ['outer rethrown boom']);
	}
});
