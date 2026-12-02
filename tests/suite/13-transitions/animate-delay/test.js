import { defineTest } from '#harness';

// adapted from svelte/tests/runtime-legacy/samples/animation-js-delay (skipped in the reference's own suite)
export default defineTest({
	spec: ['animate.play', 'animate.params', 'transition.run.delay', 'transition.run.intro-initial-state'],
	description: 'An animation with a delay is at progress 0 (tick(0, 1)) during the delay and then plays over its duration; the parameters are evaluated with the index of the item at the time of the update',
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
			const [swap] = target.querySelectorAll('button');
			const dy = (/** @type {string} */ id) => /** @type {HTMLElement} */ (target.querySelector('#' + id)).dataset.dy;
			swap.click();
			flushSync();
			// i5 is now at index 0 (no delay), i1 at index 4 (delay 40)
			assert.equal(dy('i1'), '-120');
			raf.tick(40);
			assert.equal(dy('i5'), '72');
			assert.equal(dy('i1'), '-120');
			raf.tick(90);
			assert.equal(dy('i1'), '-60');
			raf.tick(140);
			assert.equal(dy('i5'), '0');
			assert.equal(dy('i1'), '0');
			raf.tick(141);
		} finally {
			window.Element.prototype.getBoundingClientRect = original;
		}
	}
});
