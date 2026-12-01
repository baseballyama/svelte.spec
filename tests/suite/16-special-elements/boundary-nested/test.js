import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.nested'],
	description: 'The innermost boundary able to handle errors handles the error; outer content is untouched (client only)',
	kind: 'runtime',
	modes: ['client'],
	html: '<p>outer content</p><p>inner failed</p>',
	test({ logs, assert }) {
		assert.deepEqual(logs, ['inner boom']);
	}
});
