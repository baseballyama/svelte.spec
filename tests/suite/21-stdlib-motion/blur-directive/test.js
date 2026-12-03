import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.transition.directive","lib.transition.blur.css"],
	description: "in:blur blurs an inserted element from amount to 0 and fades it in; an in-only element is removed without an outro",
	html: "<button>toggle</button>",
	kind: "runtime",
	test({ target, assert, flushSync, raf }) {
		const [button] = target.querySelectorAll('button');
		button.click();
		flushSync();
		const p = target.querySelector('p');
		// a quarter of the intro: t = 0.25, u = 0.75 (linear easing: exact for any number of keyframes; not the
		// half-way point, where an intro played backwards would look the same)
		// the duration 120 ms puts 30 ms on a keyframe of the reference too (keyframes every 1/8 of the run), so the check does not depend on how the harness animation polyfill interpolates between keyframes
		raf.tick(30);
		const m = /blur\(\s*([-\d.]+)px\s*\)/.exec(p.style.filter);
		assert.ok(m && Math.abs(Number(m[1]) - 7.5) < 1e-6, 'filter ' + p.style.filter);
		assert.ok(Math.abs(Number(p.style.opacity) - 0.25) < 1e-6, 'opacity ' + p.style.opacity);
		raf.tick(121);
		assert.equal(p.style.filter, '');
		button.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>toggle</button>');
	},
});
