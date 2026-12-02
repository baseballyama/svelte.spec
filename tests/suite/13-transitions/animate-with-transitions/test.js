import { defineTest } from '#harness';

export default defineTest({
	spec: ['animate.run', 'animate.run.unchanged', 'animate.fix', 'transition.intro.local', 'transition.outro.local'],
	description: 'An element may have an animate directive and in/out transitions: in one update the added item plays its intro, the removed item its outro (and is fixed), and only the moved items are animated',
	kind: 'runtime',
	html: '<button>update</button><ul><li id="i1">1</li><li id="i2">2</li><li id="i3">3</li></ul>',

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
			assert.deepEqual([...logs].sort(), ['animate i2', 'animate i3', 'in i4', 'out i1']);
			const i1 = /** @type {HTMLElement} */ (target.querySelector('#i1'));
			assert.equal(i1.style.position, 'absolute');
			raf.tick(100);
			assert.equal(target.querySelector('#i1'), null);
			assert.deepEqual([...target.querySelectorAll('li')].map((li) => li.id), ['i4', 'i3', 'i2']);
		} finally {
			window.Element.prototype.getBoundingClientRect = original;
		}
	}
});
