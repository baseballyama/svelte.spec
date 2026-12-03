import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.transition.crossfade.directive","lib.transition.crossfade.css"],
	description: "An item moved from one keyed each block to another in the same flush uses the counterpart configuration for both its outro and its intro (layout is stubbed: the todo list is at left 0, the done list at left 200)",
	html: '<button>finish</button><ul class="todo"><li data-id="1">1</li><li data-id="2">2</li></ul><ul class="done"></ul>',
	kind: "runtime",
	test({ target, assert, flushSync, raf, window }) {
		const proto = window.Element.prototype;
		const original = proto.getBoundingClientRect;
		proto.getBoundingClientRect = function () {
			const left = this.closest?.('.done') ? 200 : 0;
			return { left, top: 0, width: 50, height: 10, right: left + 50, bottom: 10, x: left, y: 0 };
		};
		try {
			target.querySelector('button').click();
			flushSync();
			const leaving = target.querySelector('.todo [data-id="1"]');
			const arriving = target.querySelector('.done [data-id="1"]');
			assert.ok(leaving && arriving);
			// a quarter of the way, with linear easing (exact for any number of keyframes; not the half-way point,
			// where an intro and an outro give the same value)
			// the duration 120 ms puts 30 ms on a keyframe of the reference too (keyframes every 1/8 of the run), so the check does not depend on how the harness animation polyfill interpolates between keyframes
			raf.tick(30);
			// translate(x px, y px) scale(sx, sy); an omitted second argument is 0 for translate and sx for scale
			// (the CSSOM serializes translate(x, 0px) as translate(x) and scale(s, s) as scale(s))
			const translate = (li) => {
				const m = /^\s*translate\(\s*([-\d.e]+)px(?:,\s*([-\d.e]+)px)?\s*\)\s*scale\(\s*([-\d.e]+)(?:,\s*([-\d.e]+))?\s*\)\s*$/.exec(li.style.transform);
				assert.ok(m, 'transform: ' + li.style.transform);
				return [m[1], m[2] ?? 0, m[3], m[4] ?? m[3]].map(Number);
			};
			for (const li of [leaving, arriving]) assert.equal(li.style.transformOrigin, 'left top');
			// the arriving element (left 200) comes from the leaving one (left 0): dx = -200, same size;
			// intro t = 0.25, u = 0.75: translate(-150px, 0px) scale(1, 1), opacity 0.25
			const [ax, ay, asx, asy] = translate(arriving);
			assert.ok(Math.abs(ax + 150) < 1e-6 && Math.abs(ay) < 1e-6, 'arriving: ' + arriving.style.transform);
			assert.ok(Math.abs(asx - 1) < 1e-6 && Math.abs(asy - 1) < 1e-6, 'arriving scale: ' + arriving.style.transform);
			assert.ok(Math.abs(Number(arriving.style.opacity) - 0.25) < 1e-6, 'arriving opacity: ' + arriving.style.opacity);
			// the leaving element (left 0) goes to the arriving one (left 200): dx = 200;
			// outro t = 0.75, u = 0.25: translate(50px, 0px) scale(1, 1), opacity 0.75
			const [lx, ly, lsx, lsy] = translate(leaving);
			assert.ok(Math.abs(lx - 50) < 1e-6 && Math.abs(ly) < 1e-6, 'leaving: ' + leaving.style.transform);
			assert.ok(Math.abs(lsx - 1) < 1e-6 && Math.abs(lsy - 1) < 1e-6, 'leaving scale: ' + leaving.style.transform);
			assert.ok(Math.abs(Number(leaving.style.opacity) - 0.75) < 1e-6, 'leaving opacity: ' + leaving.style.opacity);
			raf.tick(121);
			assert.htmlEqual(
				target.innerHTML,
				'<button>finish</button><ul class="todo"><li data-id="2">2</li></ul><ul class="done"><li data-id="1">1</li></ul>'
			);
		} finally {
			proto.getBoundingClientRect = original;
		}
	},
});
