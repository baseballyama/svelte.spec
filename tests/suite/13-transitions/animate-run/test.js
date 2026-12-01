import { defineTest } from '#harness';

export default defineTest({
	spec: ['animate.run', 'animate.run.unchanged', 'animate.params', 'animate.play', 'animate.no-events'],
	description: 'Reordering a keyed each block calls the animation function for moved items with their old and new rectangles, and plays the configuration from 0 to 1 without events',
	kind: 'runtime',
	html: '<button>reverse</button><ul><li id="i1">1</li><li id="i2">2</li><li id="i3">3</li></ul>',

	test({ target, assert, flushSync, raf, logs, window }) {
		const original = window.Element.prototype.getBoundingClientRect;
		// jsdom has no layout: the rectangle of a list item is derived from its position in its parent
		window.Element.prototype.getBoundingClientRect = function () {
			const index = Array.prototype.indexOf.call(this.parentNode?.children ?? [], this);
			const top = index * 10;
			return /** @type {DOMRect} */ ({ top, bottom: top + 10, left: 0, right: 100, x: 0, y: top, width: 100, height: 10 });
		};

		try {
			const [button] = target.querySelectorAll('button');
			button.click();
			flushSync();
			assert.deepEqual([...logs].sort(), ['i1 0->20 undefined', 'i3 20->0 undefined', 'tick 0']);

			const [i3, i2, i1] = target.querySelectorAll('li');
			assert.equal(i1.style.marginTop, '-20px');
			assert.equal(i3.style.marginTop, '20px');
			raf.tick(50);
			assert.equal(i1.style.marginTop, '-10px');
			assert.equal(i2.style.marginTop, '');
			raf.tick(100);
			assert.equal(i1.style.marginTop, '');
			assert.equal(i3.style.marginTop, '');
			assert.equal(logs.filter((l) => l.includes('intro')).length, 0);
			assert.ok(logs.includes('tick 0.5'));
			assert.equal(logs.at(-1), 'tick 1');
			raf.tick(101);
		} finally {
			window.Element.prototype.getBoundingClientRect = original;
		}
	}
});
