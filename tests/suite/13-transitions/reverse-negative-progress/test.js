import { defineTest } from '#harness';

export default defineTest({
	spec: ['transition.reverse.intro-to-outro'],
	description: 'An outro that reverses an intro at a negative progress (the easing leaves the range 0 to 1) lasts duration times the absolute value of that progress',
	kind: 'runtime',
	html: '<button>toggle</button>',

	test({ target, assert, flushSync, raf }) {
		const [btn] = target.querySelectorAll('button');
		btn.click();
		flushSync();
		const p = /** @type {HTMLElement} */ (target.querySelector('p'));
		raf.tick(50);
		assert.equal(p.dataset.t, '-0.500');
		btn.click();
		flushSync();
		// from -0.5 to 0 in 100 * 0.5 = 50 milliseconds
		raf.tick(75);
		assert.equal(p.dataset.t, '-0.750');
		raf.tick(99);
		assert.ok(target.querySelector('p'));
		raf.tick(100);
		assert.equal(target.querySelector('p'), null);
	}
});
