import { defineTest } from '#harness';

// ported from svelte/tests/runtime-legacy/samples/dynamic-element-animation and dynamic-element-animation-2
export default defineTest({
	spec: ['animate.syntax', 'animate.run', 'animate.play', 'transition.svelte-element.replace'],
	description: 'An animate directive on a svelte:element is applied to the element of the current tag: when the tag and the order change in the same update, the new elements of moved items are animated; changing the tag alone animates nothing',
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
			const [both, tag] = target.querySelectorAll('button');
			const section = /** @type {HTMLElement} */ (target.querySelector('section'));
			both.click();
			flushSync();
			const els = /** @type {HTMLElement[]} */ ([...section.children]);
			assert.deepEqual(els.map((e) => e.tagName + e.textContent), ['P5', 'P2', 'P3', 'P4', 'P1']);
			raf.tick(0);
			assert.equal(els[0].style.transform, 'translate(0px, 120px)');
			assert.equal(els[1].style.transform, '');
			assert.equal(els[4].style.transform, 'translate(0px, -120px)');
			raf.tick(50);
			assert.equal(els[0].style.transform, 'translate(0px, 60px)');
			raf.tick(100);
			assert.equal(els[0].style.transform, '');
			assert.equal(els[4].style.transform, '');

			tag.click();
			flushSync();
			raf.tick(150);
			assert.ok([...section.children].every((e) => e.tagName === 'SPAN' && /** @type {HTMLElement} */ (e).style.transform === ''));
		} finally {
			window.Element.prototype.getBoundingClientRect = original;
		}
	}
});
