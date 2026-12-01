import { defineTest } from '#harness';

export default defineTest({
	spec: ['animate.run.unchanged', 'animate.run'],
	description: 'The animation function is not called for added or removed items, nor for items whose rectangle did not change',
	kind: 'runtime',

	test({ target, assert, flushSync, raf, logs, window }) {
		const original = window.Element.prototype.getBoundingClientRect;
		window.Element.prototype.getBoundingClientRect = function () {
			const index = Array.prototype.indexOf.call(this.parentNode?.children ?? [], this);
			const top = index * 10;
			return /** @type {DOMRect} */ ({ top, bottom: top + 10, left: 0, right: 100, x: 0, y: top, width: 100, height: 10 });
		};

		try {
			const [push, shift, unshift] = target.querySelectorAll('button');
			push.click();
			flushSync();
			assert.deepEqual(logs, []);

			// the removed item stays in the DOM while it outros, so the others keep their rectangles
			shift.click();
			flushSync();
			assert.deepEqual(logs, []);
			raf.tick(100);

			// prepending moves every existing item down
			unshift.click();
			flushSync();
			assert.deepEqual([...logs].sort(), ['i2', 'i3', 'i4']);
			raf.tick(200);
		} finally {
			window.Element.prototype.getBoundingClientRect = original;
		}
	}
});
