import { defineTest } from '#harness';

// ported from svelte/tests/runtime-legacy/samples/animation-js and animation-js-easing
export default defineTest({
	spec: ['animate.play', 'animate.run', 'transition.run.easing'],
	description: 'An animation with a tick function plays from progress 0 to 1 over its duration, with its easing; reordering again after it has finished animates again',
	kind: 'runtime',

	test({ target, assert, flushSync, raf, window }) {
		const original = window.Element.prototype.getBoundingClientRect;
		// jsdom has no layout: the rectangle of an element is derived from its position in its parent
		window.Element.prototype.getBoundingClientRect = function () {
			const index = Array.prototype.indexOf.call(this.parentNode?.children ?? [], this);
			const top = index * 30;
			return /** @type {DOMRect} */ ({ top, bottom: top + 20, left: 0, right: 100, x: 0, y: top, width: 100, height: 20 });
		};
		try {
			const [swap, restore] = target.querySelectorAll('button');
			const dy = (/** @type {string} */ id) => /** @type {HTMLElement} */ (target.querySelector('#' + id)).dataset.dy;
			swap.click();
			flushSync();
			raf.tick(0);
			assert.equal(dy('i5'), '120');
			assert.equal(dy('i1'), '-120');
			raf.tick(50);
			assert.equal(dy('i5'), '60');
			assert.equal(dy('i1'), '-60');
			raf.tick(100);
			assert.equal(dy('i5'), '0');
			assert.equal(dy('i1'), '0');

			restore.click();
			flushSync();
			raf.tick(100);
			assert.equal(dy('i1'), '120');
			assert.equal(dy('i5'), '-120');
			assert.equal(dy('i3'), '-30');
			raf.tick(150);
			assert.equal(dy('i1'), '60');
			// easing p * p: progress 0.25 at half time
			assert.equal(dy('i3'), '-22.5');
			raf.tick(200);
			raf.tick(201);
		} finally {
			window.Element.prototype.getBoundingClientRect = original;
		}
	}
});
