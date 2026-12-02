import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.failed'],
	description: 'The failed snippet is rendered with the component context of the boundary, and attachments in it run (client only: the server has no transformError)',
	kind: 'runtime',
	modes: ['client'],
	html: '<p>caught: catch me (hello)</p><div>oops!</div>',
	test({ logs, assert }) {
		assert.deepEqual(logs, ['attachment div']);
	}
});
