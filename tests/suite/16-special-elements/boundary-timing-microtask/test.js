import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.timing'],
	description: 'Without a flushSync, the failed snippet is rendered in a microtask (client only)',
	kind: 'runtime',
	modes: ['client'],
	async test({ target, logs, assert }) {
		target.querySelector('button').click();
		await new Promise((f) => setTimeout(f, 0));
		assert.deepEqual(logs, ['sync: false', 'later: true']);
	}
});
