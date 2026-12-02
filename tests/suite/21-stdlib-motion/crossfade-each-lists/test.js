import { defineTest } from '#harness';

const EPS = 1e-9;
/** Number comparison with the rounding tolerance of the chapter conventions. */
function close(assert, actual, expected, message = '') {
	if (Number.isNaN(expected)) return assert.ok(Number.isNaN(actual), message + ': expected NaN, got ' + actual);
	assert.equal(typeof actual, 'number', message + ': not a number: ' + actual);
	assert.ok(
		Math.abs(actual - expected) <= EPS * Math.max(1, Math.abs(expected)),
		message + ': ' + actual + ' is not ' + expected
	);
}
/** Parses CSS text into [property, value] pairs, normalizing insignificant white space. */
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
			raf.tick(50);
			for (const li of [leaving, arriving]) {
				assert.equal(li.style.transformOrigin, 'left top');
				assert.match(li.style.transform, /translate\(/);
			}
			// the arriving element starts at the position of the leaving one (dx = -200)
			const m = /translate\(\s*([-\d.]+)px/.exec(arriving.style.transform);
			assert.ok(Number(m[1]) < 0, 'arriving moves from the left: ' + arriving.style.transform);
			const n = /translate\(\s*([-\d.]+)px/.exec(leaving.style.transform);
			assert.ok(Number(n[1]) > 0, 'leaving moves to the right: ' + leaving.style.transform);
			raf.tick(101);
			assert.htmlEqual(
				target.innerHTML,
				'<button>finish</button><ul class="todo"><li data-id="2">2</li></ul><ul class="done"><li data-id="1">1</li></ul>'
			);
		} finally {
			proto.getBoundingClientRect = original;
		}
	},
});
