import { defineTest } from '#harness';

export default defineTest({
	spec: ['batch.depth-exceeded-boundary'],
	description: 'effect_update_depth_exceeded is reported to the error boundary nearest to the most recently scheduled effect',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	async test({ target, assert, flushSync, logs, tick }) {
		target.querySelector('button').click();
		flushSync();
		await tick();
		assert.deepEqual(logs, ['onerror true']);
		assert.htmlEqual(target.innerHTML, '<p>failed</p><button>go</button>');
	}
});
