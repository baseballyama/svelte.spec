import { defineTest } from '#harness';

export default defineTest({
	spec: ['transition.run.css-upfront', 'transition.run.css'],
	description: 'css is called when the run starts, not on later animation frames; with linear easing the style is css(t) at the elapsed fraction',
	kind: 'runtime',
	html: '<button>toggle</button>',

	test({ target, assert, flushSync, raf, instance }) {
		const [toggle] = target.querySelectorAll('button');
		toggle.click();
		flushSync();
		raf.tick(0);
		const n = instance.count();
		assert.ok(n >= 2);

		const p = /** @type {HTMLElement} */ (target.querySelector('p'));
		for (const time of [10, 30, 70, 90]) {
			raf.tick(time);
			assert.equal(Math.round(Number(p.style.opacity) * 100) / 100, time / 100);
		}
		assert.equal(instance.count(), n);

		raf.tick(100);
		toggle.click();
		flushSync();
		raf.tick(100);
		const m = instance.count();
		assert.ok(m >= n + 2);
		raf.tick(150);
		assert.equal(Math.round(Number(p.style.opacity) * 100) / 100, 0.5);
		raf.tick(200);
		assert.equal(instance.count(), m);
	}
});
