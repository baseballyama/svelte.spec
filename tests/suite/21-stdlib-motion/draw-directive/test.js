import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.transition.directive","lib.transition.draw.css","lib.transition.draw.length"],
	description: "in:draw on an SVG path animates stroke-dashoffset from the path length to 0 (getTotalLength is stubbed: jsdom has no SVG geometry)",
	html: "<button>toggle</button><svg></svg>",
	kind: "runtime",
	test({ target, assert, flushSync, raf, window }) {
		const proto = window.SVGElement.prototype;
		const had = Object.prototype.hasOwnProperty.call(proto, 'getTotalLength');
		const original = proto.getTotalLength;
		proto.getTotalLength = () => 80;
		try {
			target.querySelector('button').click();
			flushSync();
			const path = target.querySelector('path');
			// a quarter of the intro: t = 0.25, u = 0.75 (linear easing: exact for any number of keyframes; not the
			// half-way point, where an intro played backwards would look the same)
			// the duration 120 ms puts 30 ms on a keyframe of the reference too (keyframes every 1/8 of the run), so the check does not depend on how the harness animation polyfill interpolates between keyframes
			raf.tick(30);
			assert.equal(parseFloat(path.style.strokeDasharray), 80);
			assert.ok(Math.abs(parseFloat(path.style.strokeDashoffset) - 60) < 1e-6, 'offset ' + path.style.strokeDashoffset);
			raf.tick(121);
			assert.equal(path.style.strokeDashoffset, '');
		} finally {
			if (had) proto.getTotalLength = original;
			else delete proto.getTotalLength;
		}
	},
});
