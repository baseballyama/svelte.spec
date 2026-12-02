import { defineTest } from '#harness';

export default defineTest({
	spec: ['await.missing-clauses', 'await.fulfilled'],
	description: 'Without a pending fragment, the then content is removed when the expression becomes a promise that is still pending, and new then content is shown when it fulfils',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	html: '<button>new</button><button>resolve</button><output></output>',

	async test({ target, assert, flushSync }) {
		const [renew, resolve] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		await Promise.resolve();
		await Promise.resolve();
		await Promise.resolve();
		assert.htmlEqual(output.innerHTML, '<b>first</b>');

		renew.click();
		flushSync();
		await Promise.resolve();
		await Promise.resolve();
		await Promise.resolve();
		assert.htmlEqual(output.innerHTML, '');

		resolve.click();
		await Promise.resolve();
		await Promise.resolve();
		await Promise.resolve();
		assert.htmlEqual(output.innerHTML, '<b>second</b>');
	}
});
