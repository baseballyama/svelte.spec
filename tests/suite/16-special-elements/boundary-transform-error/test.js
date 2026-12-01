import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.transform-error'],
	description: 'The transformError option of mount transforms the error passed to onerror and failed (client only)',
	kind: 'runtime',
	modes: ['client'],
	html: '<div><p>transformed x</p></div>',
	test({ logs, assert }) {
		assert.deepEqual(logs, ['onerror transformed x']);
	}
});
