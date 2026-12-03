import { defineTest } from '#harness';

/** Reads the translation and scale of an inline transform `translate(x px, y px) scale(sx, sy)`. */
function parts(assert, li) {
	const m = /^\s*translate\(\s*([-\d.e]+)px,\s*([-\d.e]+)px\s*\)\s+scale\(\s*([-\d.e]+)(?:,\s*([-\d.e]+))?\s*\)\s*$/.exec(li.style.transform);
	assert.ok(m, 'transform of ' + li.textContent + ': ' + li.style.transform);
	// scale(s) with one argument is scale(s, s)
	return [m[1], m[2], m[3], m[4] ?? m[3]].map(Number);
}
function near(assert, actual, expected, message) {
	assert.ok(Math.abs(actual - expected) < 0.01, message + ': ' + actual + ' is not ' + expected);
}

export default defineTest({
	spec: ["lib.animate.flip.directive","lib.animate.flip.translate","lib.animate.flip.scale"],
	description: "animate:flip on a reordered keyed each block translates and scales each moved element from its old box to its new one (layout is stubbed: jsdom has none; the item at index i is 100 * (i + 1) wide, 20 high, at top = 20 * i)",
	html: '<button>reverse</button><ul><li style="transform-origin: 0px 0px">1</li><li style="transform-origin: 0px 0px">2</li><li style="transform-origin: 0px 0px">3</li></ul>',
	kind: "runtime",
	test({ target, assert, flushSync, raf, window }) {
		const proto = window.HTMLElement.prototype;
		// own descriptors of HTMLElement.prototype (normally none: these are inherited from Element.prototype)
		const saved = ['getBoundingClientRect', 'clientWidth', 'clientHeight'].map((k) => [k, Object.getOwnPropertyDescriptor(proto, k)]);
		const index = (node) => [...node.parentNode.children].indexOf(node);
		Object.defineProperty(proto, 'getBoundingClientRect', {
			configurable: true,
			value() {
				if (this.tagName !== 'LI') return { left: 0, top: 0, width: 0, height: 0, right: 0, bottom: 0, x: 0, y: 0 };
				const i = index(this);
				const top = 20 * i;
				const width = 100 * (i + 1);
				return { left: 0, top, width, height: 20, right: width, bottom: top + 20, x: 0, y: top };
			}
		});
		Object.defineProperty(proto, 'clientWidth', {
			configurable: true,
			get() {
				return this.tagName === 'LI' ? 100 * (index(this) + 1) : 0;
			}
		});
		Object.defineProperty(proto, 'clientHeight', { configurable: true, get: () => 20 });
		try {
			target.querySelector('button').click();
			flushSync();
			assert.deepEqual([...target.querySelectorAll('li')].map((li) => li.textContent), ['3', '2', '1']);
			const [li3, li2, li1] = target.querySelectorAll('li');
			// a quarter of the way (t = 0.25, u = 0.75; with linear easing the value is exact for any number of keyframes,
			// and it tells the direction of the animation apart, unlike the half-way point where css(t, u) = css(u, t))
			// the duration 120 ms puts 30 ms on a keyframe of the reference too (keyframes every 1/8 of the run), so the check does not depend on how the harness animation polyfill interpolates between keyframes
			raf.tick(30);
			// item 1 moved from index 0 (top 0, width 100) to index 2 (top 40, width 300):
			// dy = -40, horizontal scale from 100 / 300: translate(0, 0.75 * -40) scale(0.25 + 0.75 / 3, 1)
			const [x1, y1, sx1, sy1] = parts(assert, li1);
			near(assert, x1, 0, 'item 1 x');
			near(assert, y1, -30, 'item 1 y');
			near(assert, sx1, 0.25 + 0.75 / 3, 'item 1 scale x');
			near(assert, sy1, 1, 'item 1 scale y');
			// item 3 moved from index 2 (top 40, width 300) to index 0 (top 0, width 100):
			// dy = 40, horizontal scale from 3: translate(0, 0.75 * 40) scale(0.25 + 0.75 * 3, 1)
			const [x3, y3, sx3, sy3] = parts(assert, li3);
			near(assert, x3, 0, 'item 3 x');
			near(assert, y3, 30, 'item 3 y');
			near(assert, sx3, 2.5, 'item 3 scale x');
			near(assert, sy3, 1, 'item 3 scale y');
			// item 2 did not move: it is not animated
			assert.equal(li2.style.transform, '');
			raf.tick(121);
			assert.equal(li1.style.transform, '');
			assert.equal(li3.style.transform, '');
		} finally {
			for (const [k, d] of saved) {
				if (d) Object.defineProperty(proto, k, d);
				else delete proto[k];
			}
		}
	},
});
