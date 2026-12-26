import { defineTest } from '#harness';

export default defineTest({
	spec: ['animate.run'],
	description: 'Items are animated also after an exception of the content of a svelte:element, which a boundary has handled',
	kind: 'runtime',
	isolate: true, // svelte 5.59.2 keeps the effect of the element as the owner of the animations of later tests (sec-annex-f-animate-after-element-throw)

	test({ target, assert, flushSync, raf, logs, window }) {
		const original = window.Element.prototype.getBoundingClientRect;
		window.Element.prototype.getBoundingClientRect = function () {
			const top = [...target.querySelectorAll('i')].indexOf(/** @type {any} */ (this)) * 10;
			return /** @type {DOMRect} */ ({ top, bottom: top + 10, left: 0, right: 100, x: 0, y: top, width: 100, height: 10 });
		};
		try {
			for (const button of target.querySelectorAll('button')) {
				button.click();
				flushSync();
			}
			assert.equal(target.querySelector('p').textContent, 'failed');
			assert.deepEqual([...target.querySelectorAll('i')].map((i) => i.id), ['i2', 'i1']);
			assert.deepEqual([...logs].sort(), ['i1 0->10', 'i2 10->0']);
			raf.tick(100);
			raf.tick(101);
		} finally {
			window.Element.prototype.getBoundingClientRect = original;
		}
	}
});
