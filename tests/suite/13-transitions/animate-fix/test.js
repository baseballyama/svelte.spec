import { defineTest } from '#harness';

export default defineTest({
	spec: ['animate.fix', 'animate.unfix'],
	description: 'A removed item of an animated each block is positioned absolutely with its computed size while it outros, and its styles are restored when it is selected again',
	kind: 'runtime',

	test({ target, assert, flushSync, raf, window }) {
		const original = window.Element.prototype.getBoundingClientRect;
		window.Element.prototype.getBoundingClientRect = function () {
			const el = /** @type {HTMLElement} */ (this);
			const index = Array.prototype.indexOf.call(el.parentNode?.children ?? [], el);
			// an absolutely positioned element is drawn 5px further down in this fake layout
			const top = index * 10 + (el.style.position === 'absolute' ? 5 : 0);
			return /** @type {DOMRect} */ ({ top, bottom: top + 10, left: 0, right: 100, x: 0, y: top, width: 100, height: 10 });
		};
		// jsdom computes no sizes; the runtime reads them with the global getComputedStyle
		const original_gcs = globalThis.getComputedStyle;
		globalThis.getComputedStyle = (/** @type {Element} */ el) => {
			const style = original_gcs(el);
			return /** @type {any} */ ({ position: style.position, width: '100px', height: '10px' });
		};

		try {
			const [remove, restore] = target.querySelectorAll('button');
			const i1 = /** @type {HTMLElement} */ (target.querySelector('#i1'));
			remove.click();
			flushSync();
			assert.equal(i1.style.position, 'absolute');
			assert.equal(i1.style.width, '100px');
			assert.equal(i1.style.height, '10px');
			assert.equal(i1.style.transform, 'rotate(1deg) translate(0px, -5px)');

			raf.tick(50);
			restore.click();
			flushSync();
			assert.equal(target.querySelector('#i1'), i1);
			assert.equal(i1.style.position, '');
			assert.equal(i1.style.width, '');
			assert.equal(i1.style.height, '');
			assert.equal(i1.style.transform, 'rotate(1deg)');
			raf.tick(300);
		} finally {
			window.Element.prototype.getBoundingClientRect = original;
			globalThis.getComputedStyle = original_gcs;
		}
	}
});
