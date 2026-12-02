import { defineTest } from '#harness';

export default defineTest({
	spec: ['each.unkeyed.resume-outro', 'each.remove-transition'],
	description: 'When an unkeyed each block grows again while the items at the old positions are outroing, the item at a position that exists again is resumed and the others finish their outro (svelte test each-updates-12)',
	kind: 'runtime',

	test({ target, assert, flushSync, raf }) {
		const [clear, push] = target.querySelectorAll('button');
		const [div] = target.querySelectorAll('div');
		raf.tick(1000);
		const [one] = div.querySelectorAll('span');

		clear.click();
		flushSync();
		push.click();
		flushSync();
		raf.tick(1500);
		const spans = [...div.querySelectorAll('span')];
		assert.equal(spans.length, 2);
		assert.equal(spans[0], one);
		assert.equal(spans[0].textContent, '1');
		assert.equal(spans[0].style.opacity, '1');
		assert.equal(spans[1].style.opacity, '0.5');

		raf.tick(2000);
		assert.htmlEqual(div.innerHTML, '<span style="opacity: 1;">1</span>');
		assert.equal(div.querySelector('span'), one);
	}
});
