import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.reset-onerror'],
	description: 'The svelte_boundary_reset_onerror error is handled by the enclosing boundary (development mode; client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { dev: true },
	html: '<p>outer failed</p>',
	test({ logs, assert }) {
		assert.deepEqual(logs, [true]);
	}
});
