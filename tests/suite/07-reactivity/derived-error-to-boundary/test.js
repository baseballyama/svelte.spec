import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.error.derived-boundary'],
	description: 'An exception thrown by a derived whose owner effect is inside an error boundary is passed to that boundary, even if the reader catches exceptions',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	async test({ target, assert, flushSync, logs, tick }) {
		const [read, inc] = target.querySelectorAll('button');
		inc.click();
		flushSync();
		read.click();
		flushSync();
		await tick();
		assert.deepEqual(logs, ['onerror derived failed']);
		assert.htmlEqual(target.innerHTML, '<p>failed</p><button>inc</button>');
	}
});
