import { defineTest } from '#harness';

export default defineTest({
	spec: ['animate.abort'],
	description: 'Animating an item again aborts its running animation before measuring it',
	kind: 'runtime',

	test({ target, assert, flushSync, raf, logs, window }) {
		const original = window.Element.prototype.getBoundingClientRect;
		/** @type {string[]} */
		const measured = [];
		window.Element.prototype.getBoundingClientRect = function () {
			measured.push(`${this.id} ${/** @type {HTMLElement} */ (this).style.marginTop}`);
			const index = Array.prototype.indexOf.call(this.parentNode?.children ?? [], this);
			const top = index * 10;
			return /** @type {DOMRect} */ ({ top, bottom: top + 10, left: 0, right: 100, x: 0, y: top, width: 100, height: 10 });
		};

		try {
			const [reverse] = target.querySelectorAll('button');
			reverse.click();
			flushSync();
			raf.tick(50);
			const i1 = /** @type {HTMLElement} */ (target.querySelector('#i1'));
			assert.equal(i1.style.marginTop, '-5px');

			measured.length = 0;
			reverse.click();
			flushSync();
			// the "to" measurement happens after the previous animation was aborted
			assert.ok(measured.includes('i1 '), JSON.stringify(measured));
			logs.length = 0;
			raf.tick(75);
			assert.deepEqual([...logs].sort(), ['i1 10->0 0.25', 'i2 0->10 0.25']);
			raf.tick(150);
			raf.tick(151);
		} finally {
			window.Element.prototype.getBoundingClientRect = original;
		}
	}
});
