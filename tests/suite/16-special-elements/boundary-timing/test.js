import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.timing'],
	description: 'onerror and the failed snippet run after the throw, before the next flushSync returns (client only)',
	kind: 'runtime',
	modes: ['client'],
	test({ target, logs, assert }) {
		target.querySelector('button').click();
		assert.deepEqual(logs, [
			'mount returned, failed rendered: false',
			'onerror',
			'flushSync returned, failed rendered: true'
		]);
	}
});
