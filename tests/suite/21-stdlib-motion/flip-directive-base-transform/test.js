import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.animate.flip.directive","lib.animate.flip.css"],
	description: "animate:flip on an item with its own inline transform: while the animation runs, the transform is the item's computed transform followed by the translation and the scale (layout is stubbed: jsdom has none; each item is 100 by 20 at top = 20 * index). The end state is not checked: the harness animation polyfill removes the properties it applied, including inline values that existed before",
	html: '<button>reverse</button><ul><li style="transform-origin: 0px 0px; transform: rotate(10deg)">1</li><li style="transform-origin: 0px 0px; transform: rotate(10deg)">2</li></ul>',
	kind: "runtime",
	test({ target, assert, flushSync, raf, window }) {
		const proto = window.HTMLElement.prototype;
		const saved = ['getBoundingClientRect', 'clientWidth', 'clientHeight'].map((k) => [k, Object.getOwnPropertyDescriptor(proto, k)]);
		Object.defineProperty(proto, 'getBoundingClientRect', {
			configurable: true,
			value() {
				if (this.tagName !== 'LI') return { left: 0, top: 0, width: 0, height: 0, right: 0, bottom: 0, x: 0, y: 0 };
				const top = 20 * [...this.parentNode.children].indexOf(this);
				return { left: 0, top, width: 100, height: 20, right: 100, bottom: top + 20, x: 0, y: top };
			}
		});
		Object.defineProperty(proto, 'clientWidth', { configurable: true, get: () => 100 });
		Object.defineProperty(proto, 'clientHeight', { configurable: true, get: () => 20 });
		try {
			target.querySelector('button').click();
			flushSync();
			const [li2, li1] = target.querySelectorAll('li');
			assert.deepEqual([li2.textContent, li1.textContent], ['2', '1']);
			// a quarter of the way with linear easing (t = 0.25, u = 0.75); 30 ms of 120 ms is a keyframe of the
			// reference too, so the check does not depend on how the harness polyfill interpolates between keyframes.
			// Item 1 moved from top 0 to top 20 (dy = -20), item 2 from top 20 to top 0 (dy = 20); same size.
			raf.tick(30);
			const parse = (li) => {
				const m = /^\s*rotate\(10deg\)\s+translate\(\s*([-\d.e]+)px(?:,\s*([-\d.e]+)px)?\s*\)\s+scale\(\s*([-\d.e]+)(?:,\s*([-\d.e]+))?\s*\)\s*$/.exec(li.style.transform);
				assert.ok(m, 'transform of ' + li.textContent + ': ' + li.style.transform);
				return [m[1], m[2] ?? 0, m[3], m[4] ?? m[3]].map(Number);
			};
			const [x1, y1, sx1, sy1] = parse(li1);
			assert.ok(Math.abs(x1) < 1e-6 && Math.abs(y1 + 15) < 1e-6, 'item 1: ' + li1.style.transform);
			assert.ok(Math.abs(sx1 - 1) < 1e-6 && Math.abs(sy1 - 1) < 1e-6, 'item 1 scale: ' + li1.style.transform);
			const [x2, y2, sx2, sy2] = parse(li2);
			assert.ok(Math.abs(x2) < 1e-6 && Math.abs(y2 - 15) < 1e-6, 'item 2: ' + li2.style.transform);
			assert.ok(Math.abs(sx2 - 1) < 1e-6 && Math.abs(sy2 - 1) < 1e-6, 'item 2 scale: ' + li2.style.transform);
		} finally {
			for (const [k, d] of saved) {
				if (d) Object.defineProperty(proto, k, d);
				else delete proto[k];
			}
		}
	},
});
