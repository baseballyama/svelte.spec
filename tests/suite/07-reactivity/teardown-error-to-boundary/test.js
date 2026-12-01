import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.error.teardown'],
	description: 'An exception thrown by a teardown function is passed to the nearest error boundary that contains the effect',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	async test({ target, assert, flushSync, logs, tick }) {
		target.querySelector('button').click();
		flushSync();
		await tick();
		assert.deepEqual(logs, ['onerror teardown failed']);
		assert.htmlEqual(target.innerHTML, '<p>failed</p><button>inc</button>');
	}
});
