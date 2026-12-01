import { defineTest } from '#harness';

export default defineTest({
	spec: ['animate.syntax', 'animate.run'],
	description: 'An animate directive on a svelte:element animates its element when the keyed each block is reordered, including the new element after the tag changes',
	kind: 'runtime',

	test({ target, assert, flushSync, raf, logs, window }) {
		const original = window.Element.prototype.getBoundingClientRect;
		window.Element.prototype.getBoundingClientRect = function () {
			const index = Array.prototype.indexOf.call(this.parentNode?.children ?? [], this);
			const top = index * 10;
			return /** @type {DOMRect} */ ({ top, bottom: top + 10, left: 0, right: 100, x: 0, y: top, width: 100, height: 10 });
		};

		try {
			const [reverse, tag] = target.querySelectorAll('button');
			reverse.click();
			flushSync();
			assert.deepEqual([...logs].sort(), ['LI i1 0->10', 'LI i2 10->0']);
			raf.tick(200);

			tag.click();
			flushSync();
			assert.htmlEqual(target.querySelector('ul')?.innerHTML ?? '', '<div id="i2">2</div><div id="i1">1</div>');

			logs.length = 0;
			reverse.click();
			flushSync();
			assert.deepEqual([...logs].sort(), ['DIV i1 10->0', 'DIV i2 0->10']);
			raf.tick(400);
		} finally {
			window.Element.prototype.getBoundingClientRect = original;
		}
	}
});
