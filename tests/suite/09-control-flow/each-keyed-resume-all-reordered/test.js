import { defineTest } from '#harness';

export default defineTest({
	spec: ['each.keyed.resume-outro', 'each.keyed.order'],
	description: 'When all items of a keyed each block are outroing and they come back in another order, every item is resumed with its nodes and the content is in the new order (svelte test each-updates-13)',
	kind: 'runtime',

	test({ target, assert, flushSync, raf }) {
		const [clear, reverse] = target.querySelectorAll('button');
		const [div] = target.querySelectorAll('div');
		raf.tick(1000);
		const before = Object.fromEntries([...div.querySelectorAll('span')].map((s) => [s.textContent, s]));

		clear.click();
		flushSync();
		reverse.click();
		flushSync();
		raf.tick(3000);
		const spans = [...div.querySelectorAll('span')];
		assert.deepEqual(spans.map((s) => s.textContent), ['c', 'b', 'a']);
		assert.deepEqual(spans, [before.c, before.b, before.a]);
	}
});
