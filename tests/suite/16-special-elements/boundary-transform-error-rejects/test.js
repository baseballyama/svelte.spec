import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.transform-error-rejects'],
	description:
		'When transformError returns a thenable that rejects, the rejection reason goes to the enclosing boundary; the onerror and failed of the boundary that took the exception are not used (client only: transformError is a mount option here)',
	kind: 'runtime',
	modes: ['client'],
	html: '<div></div>',
	async test({ target, flushSync, assert, logs }) {
		await new Promise((f) => setTimeout(f, 0));
		flushSync();
		assert.htmlEqual(target.innerHTML, '<div><p>outer failed rejected by transformError</p></div>');
		assert.deepEqual(logs, ['outer onerror rejected by transformError']);
	}
});
