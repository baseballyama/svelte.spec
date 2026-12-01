import { defineTest } from '#harness';

export default defineTest({
	spec: ['animate.fix', 'sec-animateeachupdate'],
	description: 'A removed item of an animated each block is measured and fixed after the new items have been inserted, so its translation reflects the layout after the insertion',
	kind: 'runtime',
	html: '<button>replace</button><ul><li id="i1">1</li><li id="i2">2</li></ul>',

	test({ target, assert, flushSync, raf, window }) {
		const original = window.Element.prototype.getBoundingClientRect;
		// in this fake layout an absolutely positioned item is drawn at the top, other items by their index
		window.Element.prototype.getBoundingClientRect = function () {
			const el = /** @type {HTMLElement} */ (this);
			const index = Array.prototype.indexOf.call(el.parentNode?.children ?? [], el);
			const top = el.style.position === 'absolute' ? 0 : index * 10;
			return /** @type {DOMRect} */ ({ top, bottom: top + 10, left: 0, right: 100, x: 0, y: top, width: 100, height: 10 });
		};
		const original_gcs = globalThis.getComputedStyle;
		globalThis.getComputedStyle = (/** @type {Element} */ el) => {
			const style = original_gcs(el);
			return /** @type {any} */ ({ position: style.position, width: '100px', height: '10px' });
		};

		try {
			const [button] = target.querySelectorAll('button');
			const i1 = /** @type {HTMLElement} */ (target.querySelector('#i1'));
			button.click();
			flushSync();
			// i0 was inserted before i1, so i1 is measured at index 1 (top 10) and drawn at top 0 once fixed
			assert.deepEqual(
				[...target.querySelectorAll('li')].map((li) => li.id),
				['i0', 'i1', 'i2']
			);
			assert.equal(i1.style.position, 'absolute');
			assert.equal(i1.style.transform, 'translate(0px, 10px)');
			raf.tick(300);
		} finally {
			window.Element.prototype.getBoundingClientRect = original;
			globalThis.getComputedStyle = original_gcs;
		}
	}
});
