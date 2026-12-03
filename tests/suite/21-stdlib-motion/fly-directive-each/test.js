import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.transition.directive","lib.transition.fly.css"],
	description: "transition:fly on keyed each items: an inserted item flies in from (x, y) and a removed item flies out, then is removed",
	html: "<button>add</button><button>remove</button><ul><li>1</li></ul>",
	kind: "runtime",
	test({ target, assert, flushSync, raf }) {
		const [add, remove] = target.querySelectorAll('button');
		add.click();
		flushSync();
		const [, li2] = target.querySelectorAll('li');
		// a quarter of the intro: t = 0.25, u = 0.75 (linear easing: exact for any number of keyframes; not the half-way
		// point, where an intro played backwards would look the same)
		// the duration 120 ms puts 30 ms on a keyframe of the reference too (keyframes every 1/8 of the run), so the check does not depend on how the harness animation polyfill interpolates between keyframes
		raf.tick(30);
		const m = /translate\(\s*([-\d.]+)px,\s*([-\d.]+)em\s*\)/.exec(li2.style.transform);
		assert.ok(m, 'transform ' + li2.style.transform);
		assert.ok(Math.abs(Number(m[1]) - 75) < 1e-6, 'x at a quarter: ' + m[1]);
		assert.ok(Math.abs(Number(m[2]) - 1.5) < 1e-6, 'y at a quarter: ' + m[2]);
		assert.ok(Math.abs(Number(li2.style.opacity) - 0.25) < 1e-6, 'opacity at a quarter: ' + li2.style.opacity);
		raf.tick(150);
		assert.equal(li2.style.transform, '');
		remove.click();
		flushSync();
		const li1 = target.querySelector('li');
		// a quarter of the outro: t runs from 1 to 0, so t = 0.75, u = 0.25
		raf.tick(180);
		const o = /translate\(\s*([-\d.]+)px,\s*([-\d.]+)em\s*\)/.exec(li1.style.transform);
		assert.ok(o && Math.abs(Number(o[1]) - 25) < 1e-6, 'outro x at a quarter: ' + li1.style.transform);
		assert.ok(Math.abs(Number(o[2]) - 0.5) < 1e-6, 'outro y at a quarter: ' + li1.style.transform);
		assert.ok(Math.abs(Number(li1.style.opacity) - 0.75) < 1e-6, 'outro opacity at a quarter: ' + li1.style.opacity);
		raf.tick(300);
		assert.htmlEqual(target.innerHTML, '<button>add</button><button>remove</button><ul><li>2</li></ul>');
	},
});
