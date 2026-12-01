import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.able', 'svelte-boundary.failed-falsy'],
	description: 'A falsy failed property is not rendered; a boundary with a callable onerror handles the error (client only)',
	kind: 'runtime',
	modes: ['client'],
	html: '<div></div>',
	test({ logs, assert }) {
		assert.deepEqual(logs, ['onerror x']);
	}
});
