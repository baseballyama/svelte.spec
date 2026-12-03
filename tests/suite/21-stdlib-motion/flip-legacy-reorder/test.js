import { defineTest } from '#harness';

/** Reads the translation and scale of an inline transform `translate(x px, y px) scale(sx, sy)`. */
function parts(assert, node) {
	const m = /^\s*translate\(\s*([-\d.e]+)px,\s*([-\d.e]+)px\s*\)\s+scale\(\s*([-\d.e]+)(?:,\s*([-\d.e]+))?\s*\)\s*$/.exec(node.style.transform);
	assert.ok(m, 'transform of ' + node.textContent.trim() + ': ' + node.style.transform);
	// scale(s) with one argument is scale(s, s)
	return [m[1], m[2], m[3], m[4] ?? m[3]].map(Number);
}

export default defineTest({
	spec: ["lib.animate.flip.directive"],
	description: "Legacy mode: animate:flip with its defaults on a reversed keyed each block moves the items to the new order, keeps their bindings, animates the moved items from their old positions with the default duration and easing, and leaves them without a transform at the end (the original sample starts with a checked item; here it is checked by a click; layout is stubbed: each label is 100 by 20 at top = 20 * index; ported from runtime-legacy/animation-flip)",
	compileOptions: { runes: false },
	html: '<button>Shuffle</button><div class="list"><label><input type="checkbox"> write some docs</label><label><input type="checkbox"> start writing JSConf talk</label><label><input type="checkbox"> buy some milk</label></div>',
	kind: "runtime",
	test({ target, assert, flushSync, raf, window }) {
		const proto = window.HTMLElement.prototype;
		const saved = ['getBoundingClientRect', 'clientWidth', 'clientHeight'].map((k) => [k, Object.getOwnPropertyDescriptor(proto, k)]);
		Object.defineProperty(proto, 'getBoundingClientRect', {
			configurable: true,
			value() {
				if (this.tagName !== 'LABEL') return { left: 0, top: 0, width: 0, height: 0, right: 0, bottom: 0, x: 0, y: 0 };
				const top = 20 * [...this.parentNode.children].indexOf(this);
				return { left: 0, top, width: 100, height: 20, right: 100, bottom: top + 20, x: 0, y: top };
			}
		});
		Object.defineProperty(proto, 'clientWidth', { configurable: true, get: () => 100 });
		Object.defineProperty(proto, 'clientHeight', { configurable: true, get: () => 20 });
		try {
			const inputs = target.querySelectorAll('input');
			inputs[2].click();
			flushSync();
			target.querySelector('button').click();
			flushSync();
			assert.deepEqual(
				[...target.querySelectorAll('label')].map((l) => l.textContent.trim()),
				['buy some milk', 'start writing JSConf talk', 'write some docs']
			);
			assert.deepEqual([...target.querySelectorAll('input')].map((i) => i.checked), [true, false, false]);
			const [milk, talk, docs] = target.querySelectorAll('label');
			// the animations start in the flush of the click
			const start = raf.time;
			raf.tick(start + 100);
			const [x1, y1, sx1, sy1] = parts(assert, docs);
			assert.ok(Math.abs(x1) < 1e-6, 'docs x: ' + x1);
			// default duration Math.sqrt(40) * 120 (about 759 ms) and default easing cubicOut. The value between two
			// keyframes is interpolated and the number of keyframes is implementation-defined (13-transitions), so only
			// bounds are exact: cubicOut is concave, so any piecewise-linear interpolation of it lies between the
			// value with linear easing (one keyframe interval) and the value with cubicOut itself
			const duration = Math.sqrt(40) * 120;
			const cubicOut = (t) => (t - 1) ** 3 + 1;
			const lower = -40 * (1 - 100 / duration);
			const upper = -40 * (1 - cubicOut(100 / duration));
			assert.ok(y1 >= lower - 1e-6 && y1 <= upper + 1e-6, 'docs y at 100 ms: ' + y1 + ' is not in [' + lower + ', ' + upper + ']');
			assert.ok(Math.abs(sx1 - 1) < 1e-6 && Math.abs(sy1 - 1) < 1e-6, 'docs not scaled: ' + docs.style.transform);
			const [x3, y3] = parts(assert, milk);
			assert.ok(Math.abs(x3) < 1e-6, 'milk x: ' + x3);
			assert.ok(y3 > 0 && y3 < 40, 'milk moves up from 40px below: ' + y3);
			assert.ok(Math.abs(y1 + y3) < 1e-6, 'symmetric moves: ' + y1 + ', ' + y3);
			assert.equal(talk.style.transform, '', 'the unmoved item is not animated');
			// the default duration: still running just before Math.sqrt(40) * 120 ms, finished just after it
			raf.tick(start + 758);
			assert.notEqual(docs.style.transform, '', 'docs still animated at 758 ms');
			assert.notEqual(milk.style.transform, '', 'milk still animated at 758 ms');
			raf.tick(start + 760);
			assert.equal(docs.style.transform, '');
			assert.equal(milk.style.transform, '');
			assert.htmlEqual(
				target.querySelector('.list').innerHTML,
				'<label><input type="checkbox"> buy some milk</label><label><input type="checkbox"> start writing JSConf talk</label><label><input type="checkbox"> write some docs</label>'
			);
		} finally {
			for (const [k, d] of saved) {
				if (d) Object.defineProperty(proto, k, d);
				else delete proto[k];
			}
		}
	},
});
