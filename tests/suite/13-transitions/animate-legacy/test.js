import { defineTest } from '#harness';

export default defineTest({
	spec: ['animate.run', 'animate.params', 'animate.play', 'animate.run.unchanged'],
	description: 'In legacy mode, reordering a keyed each block animates the moved items with the parameters of the directive',
	kind: 'runtime',
	html: '<button>reverse</button><ul><li id="i1">1</li><li id="i2">2</li><li id="i3">3</li></ul>',

	test({ target, assert, flushSync, raf, logs, window }) {
		const original = window.Element.prototype.getBoundingClientRect;
		// jsdom has no layout: the rectangle of an element is derived from its position in its parent
		window.Element.prototype.getBoundingClientRect = function () {
			const index = Array.prototype.indexOf.call(this.parentNode?.children ?? [], this);
			const top = index * 30;
			return /** @type {DOMRect} */ ({ top, bottom: top + 20, left: 0, right: 100, x: 0, y: top, width: 100, height: 20 });
		};
		try {
			target.querySelector('button')?.click();
			flushSync();
			assert.deepEqual([...logs].sort(), ['i1 0->60 1', 'i3 60->0 3']);
			const i1 = /** @type {HTMLElement} */ (target.querySelector('#i1'));
			raf.tick(50);
			assert.equal(i1.style.marginTop, '-30px');
			raf.tick(100);
			assert.equal(i1.style.marginTop, '');
		} finally {
			window.Element.prototype.getBoundingClientRect = original;
		}
	}
});
