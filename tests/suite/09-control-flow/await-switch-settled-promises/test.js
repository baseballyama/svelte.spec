import { defineTest } from '#harness';

export default defineTest({
	spec: ['await.fulfilled', 'await.rejected', 'await.pending', 'await.then-update'],
	description: 'Switching to promises that are already settled shows their branch once their reactions have run; switching to a pending promise shows the pending branch (svelte tests await-resolve, await-resolve-2)',
	kind: 'runtime',
	html: '<button>b</button><button>c</button><button>d</button><button>a</button><output><i>pending</i></output>',
	ssrHtml: '<button>b</button><button>c</button><button>d</button><button>a</button><output><i>pending</i></output>',

	async test({ target, assert, flushSync }) {
		const [b, c, d, a] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		await Promise.resolve();
		await Promise.resolve();
		await Promise.resolve();
		assert.htmlEqual(output.innerHTML, '<b>a</b>');

		b.click();
		await Promise.resolve();
		await Promise.resolve();
		await Promise.resolve();
		assert.htmlEqual(output.innerHTML, '<b>b</b>');

		c.click();
		await Promise.resolve();
		await Promise.resolve();
		await Promise.resolve();
		assert.htmlEqual(output.innerHTML, '<s>c</s>');

		d.click();
		flushSync();
		await Promise.resolve();
		await Promise.resolve();
		await Promise.resolve();
		assert.htmlEqual(output.innerHTML, '<i>pending</i>');

		a.click();
		await Promise.resolve();
		await Promise.resolve();
		await Promise.resolve();
		assert.htmlEqual(output.innerHTML, '<b>a</b>');
	}
});
