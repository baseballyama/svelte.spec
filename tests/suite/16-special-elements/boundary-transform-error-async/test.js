import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.transform-error'],
	description: 'A thenable returned by transformError is awaited (client only)',
	kind: 'runtime',
	modes: ['client'],
	html: '<div></div>',
	async test({ target, flushSync, assert }) {
		await new Promise((f) => setTimeout(f, 0));
		flushSync();
		assert.htmlEqual(target.innerHTML, '<div><p>async x</p></div>');
	}
});
