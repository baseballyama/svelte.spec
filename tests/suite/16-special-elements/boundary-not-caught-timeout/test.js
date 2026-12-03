import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.not-caught'],
	description:
		'An exception thrown by a setTimeout callback scheduled from an effect inside the boundary is outside the rendering process: it is an uncaught exception, onerror is not called, the failed snippet is not rendered and the content stays (no server mode: effects do not run on the server)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	runtimeError: 'spec_user_timeout_error',
	async test({ target, flushSync, logs, assert }) {
		await new Promise((f) => setTimeout(f, 20));
		flushSync();
		await Promise.resolve();
		assert.htmlEqual(target.innerHTML, '<p>true</p>');
		assert.deepEqual(logs, []);
	}
});
