import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.no-handler'],
	description: 'A boundary without onerror and failed lets the error reach the enclosing boundary (client only)',
	kind: 'runtime',
	modes: ['client'],
	html: '<p>outer failed</p>',
	test({ logs, assert }) {
		assert.deepEqual(logs, ['outer inner']);
	}
});
