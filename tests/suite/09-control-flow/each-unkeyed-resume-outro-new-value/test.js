import { defineTest } from '#harness';

export default defineTest({
	spec: ['each.unkeyed.resume-outro', 'each.unkeyed.shrink'],
	description: 'When an unkeyed each block grows again while its items are outroing, the resumed item at position 0 keeps its DOM node and its context refers to the new element at that position, which differs from the element it had before; the item at position 1 finishes its outro',
	kind: 'runtime',
	html: '<button>clear</button><button>z</button><div><span>a0</span><span>b1</span></div>',

	test({ target, assert, flushSync, raf }) {
		const [clear, z] = target.querySelectorAll('button');
		const [div] = target.querySelectorAll('div');
		const [first, second] = div.querySelectorAll('span');

		clear.click();
		flushSync();
		raf.tick(300);
		assert.equal(first.isConnected, true);
		assert.equal(second.isConnected, true);

		z.click();
		flushSync();
		raf.tick(500);
		assert.equal(div.querySelector('span'), first);
		assert.equal(first.textContent, 'z0');
		assert.equal(second.isConnected, true);

		raf.tick(2000);
		assert.equal(second.isConnected, false);
		assert.equal(div.querySelectorAll('span').length, 1);
		assert.equal(div.querySelector('span'), first);
		assert.equal(first.textContent, 'z0');
	}
});
