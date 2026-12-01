import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.failed-read'],
	description: 'The failed property is read when the boundary handles the error, before onerror runs: a change made by onerror is not seen (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { runes: true },
	html: '<p>failed x</p>',
	test({ logs, assert }) {
		assert.deepEqual(logs, ['onerror']);
	}
});
