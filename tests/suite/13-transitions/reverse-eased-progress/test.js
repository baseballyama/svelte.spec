import { defineTest } from '#harness';

export default defineTest({
	spec: ['transition.reverse.intro-to-outro', 'transition.run.easing'],
	description: 'A reversed run starts from the eased progress the other run had reached and lasts duration times that progress',
	kind: 'runtime',
	html: '<button>toggle</button>',

	test({ target, assert, flushSync, raf }) {
		const [btn] = target.querySelectorAll('button');
		btn.click();
		flushSync();
		const p = /** @type {HTMLElement} */ (target.querySelector('p'));
		raf.tick(50);
		assert.equal(p.dataset.t, '0.25');
		btn.click();
		flushSync();
		// the outro goes from 0.25 to 0 in 25ms, with progress 0.25 - 0.25 * easing(e / 25)
		raf.tick(60);
		assert.equal(Number(p.dataset.t).toFixed(4), (0.25 - 0.25 * 0.16).toFixed(4));
		raf.tick(74);
		assert.ok(target.querySelector('p'));
		raf.tick(75);
		assert.equal(target.querySelector('p'), null);
	}
});
