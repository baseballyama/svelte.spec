import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.transition.directive","lib.transition.slide.css"],
	description: "out:slide shrinks the height and vertical padding of an element with overflow hidden, then removes it",
	html: "<button>toggle</button><div style=\"height: 40px; padding-top: 10px\">content</div>",
	kind: "runtime",
	test({ target, assert, flushSync, raf }) {
		const [button] = target.querySelectorAll('button');
		button.click();
		flushSync();
		const div = target.querySelector('div');
		// a quarter of the outro: t runs from 1 to 0, so t = 0.75 (linear easing: exact for any number of keyframes;
		// not the half-way point, where an outro played backwards would look the same)
		// the duration 120 ms puts 30 ms on a keyframe of the reference too (keyframes every 1/8 of the run), so the check does not depend on how the harness animation polyfill interpolates between keyframes
		raf.tick(30);
		assert.equal(div.style.overflow, 'hidden');
		assert.ok(Math.abs(parseFloat(div.style.height) - 30) < 1e-6, 'height ' + div.style.height);
		assert.ok(Math.abs(parseFloat(div.style.paddingTop) - 7.5) < 1e-6, 'padding-top ' + div.style.paddingTop);
		raf.tick(121);
		assert.htmlEqual(target.innerHTML, '<button>toggle</button>');
	},
});
