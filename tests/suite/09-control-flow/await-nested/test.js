import { defineTest } from '#harness';

export default defineTest({
	spec: ['await.fulfilled', 'await.pending', 'await.value-pattern'],
	description: 'An await block inside the then branch of another await block shows its own pending and then branches',
	kind: 'runtime',
	html: '<button>outer</button><button>inner</button><button>wrapped</button><output><i>outer…</i></output>',

	async test({ target, assert, flushSync }) {
		const [, inner, wrapped] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		wrapped.click();
		await Promise.resolve();
		await Promise.resolve();
		await Promise.resolve();
		flushSync();
		await Promise.resolve();
		await Promise.resolve();
		await Promise.resolve();
		assert.htmlEqual(output.innerHTML, '<i>inner…</i>');
		inner.click();
		await Promise.resolve();
		await Promise.resolve();
		await Promise.resolve();
		assert.htmlEqual(output.innerHTML, '<b>x</b>');
	}
});
