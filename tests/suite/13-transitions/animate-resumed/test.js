import { defineTest } from '#harness';

export default defineTest({
	spec: ['animate.run.resumed', 'animate.run'],
	description: 'An item whose removal had started and that is selected again is not animated, even when it moves; the other moved items are',
	kind: 'runtime',
	html: '<button>remove</button><button>restore</button><ul><li id="i1">1</li><li id="i2">2</li><li id="i3">3</li></ul>',

	test({ target, assert, flushSync, raf, logs, window }) {
		const original = window.Element.prototype.getBoundingClientRect;
		// jsdom has no layout: the rectangle of a list item is derived from its position in its parent
		window.Element.prototype.getBoundingClientRect = function () {
			const index = Array.prototype.indexOf.call(this.parentNode?.children ?? [], this);
			const top = index * 10;
			return /** @type {DOMRect} */ ({ top, bottom: top + 10, left: 0, right: 100, x: 0, y: top, width: 100, height: 10 });
		};
		const original_gcs = globalThis.getComputedStyle;
		globalThis.getComputedStyle = (/** @type {Element} */ el) => {
			const style = original_gcs(el);
			return /** @type {any} */ ({ position: style.position, width: '100px', height: '10px' });
		};

		try {
			const [remove, restore] = target.querySelectorAll('button');
			remove.click();
			flushSync();
			raf.tick(50);

			logs.length = 0;
			restore.click();
			flushSync();
			assert.deepEqual(logs, ['animate i3 20->0']);
			assert.deepEqual(
				[...target.querySelectorAll('li')].map((li) => li.id),
				['i3', 'i2', 'i1']
			);
			raf.tick(300);
		} finally {
			window.Element.prototype.getBoundingClientRect = original;
			globalThis.getComputedStyle = original_gcs;
		}
	}
});
