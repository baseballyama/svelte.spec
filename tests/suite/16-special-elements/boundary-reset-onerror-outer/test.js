import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.reset-onerror'],
	description: 'The error thrown by reset inside onerror is handled by the enclosing boundary; the inner content is not recreated (development mode; client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { dev: true },
	html: '<p>outer failed</p>',
	test({ logs, assert }) {
		assert.deepEqual(logs, ['content created', 'inner onerror', 'outer onerror']);
	}
});
