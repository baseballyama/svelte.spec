import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.transition.directive","lib.transition.fade.css"],
	description: "Legacy mode: transition:fade fades an element out to 0 and back in to its computed opacity",
	html: '<button>toggle</button><p style="opacity: 0.5">hello</p>',
	kind: "runtime",
	test({ target, assert, flushSync, raf }) {
		const [button] = target.querySelectorAll('button');
		button.click();
		flushSync();
		const p = target.querySelector('p');
		// a quarter of the outro: t runs from 1 to 0, so t = 0.75 and opacity 0.75 * 0.5 (fade's default easing is
		// linear: exact for any number of keyframes; not the half-way point, where an outro played backwards looks the same)
		raf.tick(25);
		assert.ok(Math.abs(Number(p.style.opacity) - 0.375) < 1e-6, 'outro at a quarter: ' + p.style.opacity);
		raf.tick(101);
		assert.equal(target.querySelector('p'), null);
		button.click();
		flushSync();
		const p2 = target.querySelector('p');
		// a quarter of the intro: t = 0.25, opacity 0.25 * 0.5
		raf.tick(126);
		assert.ok(Math.abs(Number(p2.style.opacity) - 0.125) < 1e-6, 'intro at a quarter: ' + p2.style.opacity);
		raf.tick(300);
		assert.equal(target.querySelector('p'), p2);
	},
});
