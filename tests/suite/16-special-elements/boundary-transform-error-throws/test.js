import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.transform-error-throws'],
	description:
		'An exception thrown by transformError goes to the enclosing boundary; the onerror and failed of the boundary that took the exception are not used, and the enclosing boundary applies transformError to the new exception (client only: transformError is a mount option here)',
	kind: 'runtime',
	modes: ['client'],
	html: '<div><p>outer failed T2 thrown by transformError</p></div>',
	async test({ target, flushSync, assert, logs }) {
		await new Promise((f) => setTimeout(f, 0));
		flushSync();
		assert.htmlEqual(target.innerHTML, '<div><p>outer failed T2 thrown by transformError</p></div>');
		assert.deepEqual(logs, ['outer onerror T2 thrown by transformError']);
	}
});
