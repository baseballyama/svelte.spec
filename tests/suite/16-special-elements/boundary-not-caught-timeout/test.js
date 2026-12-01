import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.not-caught'],
	description: 'Work scheduled with setTimeout is outside the rendering process; the boundary is unaffected by it',
	kind: 'runtime',
	modes: ['client'],
	async test({ target, flushSync, logs, assert }) {
		await new Promise((f) => setTimeout(f, 10));
		flushSync();
		assert.htmlEqual(target.innerHTML, '<p>true</p>');
		assert.deepEqual(logs, ['caught by user code']);
	}
});
