import { defineTest } from '#harness';

export default defineTest({
	spec: ['await.pending', 'await.fulfilled', 'await.rejected', 'await.server.pending', 'await.hydrate.pending'],
	description: 'In development mode, the await block shows the pending, then and catch branches as the promise settles',
	kind: 'runtime',
	compileOptions: { dev: true },
	html: '<button>resolve</button><button>new</button><button>reject</button><output><i>pending</i></output>',

	async test({ target, assert, flushSync }) {
		const [resolve, renew, reject] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		resolve.click();
		await Promise.resolve();
		await Promise.resolve();
		await Promise.resolve();
		assert.htmlEqual(output.innerHTML, '<b>done</b>');

		renew.click();
		flushSync();
		assert.htmlEqual(output.innerHTML, '<i>pending</i>');

		reject.click();
		await Promise.resolve();
		await Promise.resolve();
		await Promise.resolve();
		assert.htmlEqual(output.innerHTML, '<s>oops</s>');
	}
});
