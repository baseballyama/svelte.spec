import { defineTest } from '#harness';

const b = '<button>+</button><button>shift</button>';

export default defineTest({
	spec: ['async.expr.await-block', 'async.pending.only-if-pending', 'async.effect-pending.count'],
	description: 'The run of the expression of {#await await expr} inside a boundary with a pending snippet is not pending work of the boundary: the boundary shows its content at once (the await block shows its own pending branch, not the pending snippet of the boundary) and $effect.pending() stays 0, on creation and on update; on the server the boundary renders its pending snippet',
	kind: 'runtime',
	// the reference keeps a batch of this test that no public API completes; run it in a worker of its own
	isolate: true,
	compileOptions: { experimental: { async: true } },
	html: `${b}<span>0</span><p>loading</p>`,
	// the server renders the pending snippet of a boundary that has one (async.ssr.pending)
	ssrHtml: `${b}<p>boundary pending</p>`,

	async test({ assert, target, tick }) {
		const [inc, shift] = target.querySelectorAll('button');

		await tick();
		assert.htmlEqual(target.innerHTML, `${b}<span>0</span><p>loading</p>`);

		shift.click();
		await tick();
		assert.htmlEqual(target.innerHTML, `${b}<span>0</span><p>then 1</p>`);

		inc.click();
		await tick();
		assert.htmlEqual(target.innerHTML, `${b}<span>0</span><p>loading</p>`);

		shift.click();
		await tick();
		assert.htmlEqual(target.innerHTML, `${b}<span>0</span><p>then 2</p>`);
	}
});
