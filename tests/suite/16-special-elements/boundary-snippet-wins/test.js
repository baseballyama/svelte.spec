import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.snippet-wins'],
	description: 'A failed snippet child takes precedence over a failed attribute (client only)',
	kind: 'runtime',
	modes: ['client'],
	html: '<p>snippet</p>',
	test({ logs, assert }) {
		assert.deepEqual(logs, []);
	}
});
