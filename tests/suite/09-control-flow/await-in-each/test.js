import { defineTest } from '#harness';

export default defineTest({
	spec: ['await.pending', 'await.fulfilled', 'each.keyed.insert', 'each.keyed.reuse'],
	description: 'Await blocks inside the items of a keyed each block settle independently, keep their state when other items are inserted and render pending content for a new item',
	kind: 'runtime',
	html: '<button>resolve b</button><button>add c</button><button>resolve a</button><p><i>a…</i><i>b…</i></p>',

	async test({ target, assert, flushSync }) {
		const [rb, add, ra] = target.querySelectorAll('button');
		const [p] = target.querySelectorAll('p');
		rb.click();
		await Promise.resolve();
		await Promise.resolve();
		await Promise.resolve();
		assert.htmlEqual(p.innerHTML, '<i>a…</i><b>B</b>');

		add.click();
		flushSync();
		await Promise.resolve();
		await Promise.resolve();
		await Promise.resolve();
		assert.htmlEqual(p.innerHTML, '<i>c…</i><i>a…</i><b>B</b>');

		ra.click();
		await Promise.resolve();
		await Promise.resolve();
		await Promise.resolve();
		assert.htmlEqual(p.innerHTML, '<i>c…</i><b>A</b><b>B</b>');
	}
});
