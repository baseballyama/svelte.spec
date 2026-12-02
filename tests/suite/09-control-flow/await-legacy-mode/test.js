import { defineTest } from '#harness';

export default defineTest({
	spec: ['await.pending', 'await.fulfilled', 'await.rejected', 'await.non-thenable', 'await.then-update', 'await.server.pending', 'await.server.value', 'await.hydrate.pending'],
	description: 'In legacy mode, the await block shows the pending, then and catch branches as the promise settles, and a non-thenable value updates the then branch in place',
	kind: 'runtime',
	compileOptions: { runes: false },
	html: '<button>resolve</button><button>new</button><button>reject</button><button>inc</button><output><i>pending</i></output><p><b>1</b></p>',

	async test({ target, assert, flushSync }) {
		const [resolve, renew, reject, inc] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		const [p] = target.querySelectorAll('p');
		const b = p.querySelector('b');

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

		inc.click();
		flushSync();
		assert.htmlEqual(p.innerHTML, '<b>2</b>');
		assert.equal(p.querySelector('b'), b);
	}
});
