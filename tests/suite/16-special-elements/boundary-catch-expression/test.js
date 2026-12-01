import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.catch.render', 'svelte-boundary.onerror'],
	description: 'An error thrown by a template expression while the content is created is handled (client only)',
	kind: 'runtime',
	modes: ['client'],
	html: '<p>failed: expr</p>',
	test({ logs, assert }) {
		assert.deepEqual(logs, ['onerror expr']);
	}
});
