import { defineTest } from '#harness';

export default defineTest({
	spec: ['transition.reverse.outro-to-intro'],
	description: 'An intro that reverses an outro at a progress above 1 (the easing leaves the range 0 to 1) lasts duration times the absolute value of 1 minus that progress',
	kind: 'runtime',
	html: '<button>toggle</button><p></p>',

	test({ target, assert, flushSync, raf }) {
		const [btn] = target.querySelectorAll('button');
		const p = /** @type {HTMLElement} */ (target.querySelector('p'));
		p.addEventListener('introend', () => console.log('introend'));
		btn.click();
		flushSync();
		raf.tick(50);
		assert.equal(p.dataset.t, '1.500');
		btn.click();
		flushSync();
		// from 1.5 to 1 in 100 * 0.5 = 50 milliseconds
		raf.tick(75);
		assert.equal(p.dataset.t, '1.750');
		raf.tick(100);
		assert.equal(p.dataset.t, '1.000');
		assert.equal(target.querySelector('p'), p);
	}
});
