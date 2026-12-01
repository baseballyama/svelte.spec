import { defineTest } from '#harness';

export default defineTest({
	spec: ['animate.fix.positioned'],
	description: 'A removed item whose computed position is absolute is not fixed: its inline position, width, height and transform are left unchanged',
	kind: 'runtime',

	test({ target, assert, flushSync, raf, window }) {
		const original = window.Element.prototype.getBoundingClientRect;
		window.Element.prototype.getBoundingClientRect = function () {
			const el = /** @type {HTMLElement} */ (this);
			const index = Array.prototype.indexOf.call(el.parentNode?.children ?? [], el);
			const top = index * 10 + 5;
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
			assert.equal(original_gcs(i1).position, 'absolute');
			button.click();
			flushSync();
			assert.ok(i1.isConnected);
			assert.equal(i1.style.position, 'absolute');
			assert.equal(i1.style.width, '50px');
			assert.equal(i1.style.height, '');
			assert.equal(i1.style.transform, 'rotate(1deg)');
			raf.tick(300);
		} finally {
			window.Element.prototype.getBoundingClientRect = original;
			globalThis.getComputedStyle = original_gcs;
		}
	}
});
