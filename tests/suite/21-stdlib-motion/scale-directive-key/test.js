import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.transition.directive","lib.transition.scale.css"],
	description: "transition:scale in a key block: when the key changes the old element scales out while the new one scales in from start (checked a quarter of the way, which tells the directions apart)",
	html: "<button>next</button><p>0</p>",
	kind: "runtime",
	test({ target, assert, flushSync, raf }) {
		target.querySelector('button').click();
		flushSync();
		const ps = target.querySelectorAll('p');
		assert.equal(ps.length, 2);
		// a quarter of the way (linear easing: exact for any number of keyframes; not the half-way point, where
		// intro and outro give the same value): the old element at t = 0.75 gives scale(1 - 0.5 * 0.25),
		// the new one at t = 0.25 gives scale(1 - 0.5 * 0.75)
		// the duration 120 ms puts 30 ms on a keyframe of the reference too (keyframes every 1/8 of the run), so the check does not depend on how the harness animation polyfill interpolates between keyframes
		raf.tick(30);
		const expected = { 0: 0.875, 1: 0.625 };
		for (const p of ps) {
			const m = /scale\(\s*([-\d.]+)\s*\)/.exec(p.style.transform);
			assert.ok(m && Math.abs(Number(m[1]) - expected[p.textContent]) < 1e-6, p.textContent + ': ' + p.style.transform);
		}
		raf.tick(121);
		assert.htmlEqual(target.innerHTML, '<button>next</button><p>1</p>');
	},
});
