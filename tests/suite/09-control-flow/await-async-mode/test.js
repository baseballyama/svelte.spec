import { defineTest } from '#harness';

export default defineTest({
	spec: ['await.pending', 'await.fulfilled', 'await.non-thenable', 'await.then-update', 'await.server.pending', 'await.server.value', 'await.hydrate.pending'],
	description: 'With experimental.async enabled, await blocks show the pending branch for a pending promise and the then branch when it fulfils or for a non-thenable value',
	kind: 'runtime',
	compileOptions: { experimental: { async: true } },
	ssrHtml: '<button>resolve</button><button>inc</button><output><i>pending</i></output><p><u>1</u></p>',

	async test({ target, assert, tick }) {
		await tick();
		const [resolve, inc] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		const [p] = target.querySelectorAll('p');
		assert.htmlEqual(output.innerHTML, '<i>pending</i>');
		assert.htmlEqual(p.innerHTML, '<u>1</u>');
		const u = p.querySelector('u');

		resolve.click();
		await tick();
		assert.htmlEqual(output.innerHTML, '<b>done</b>');

		inc.click();
		await tick();
		assert.htmlEqual(p.innerHTML, '<u>2</u>');
		assert.equal(p.querySelector('u'), u);
	}
});
