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
	spec: ["lib.animate.flip.directive","lib.animate.flip.translate"],
	description: "animate:flip on a reordered keyed each block translates each moved element from its old position to its new one (layout is stubbed: jsdom has none; every item is 100 by 20 at top = 20 * index)",
	html: '<button>reverse</button><ul><li style="transform-origin: 0px 0px">1</li><li style="transform-origin: 0px 0px">2</li><li style="transform-origin: 0px 0px">3</li></ul>',
	kind: "runtime",
	test({ target, assert, flushSync, raf, window }) {
		const proto = window.HTMLElement.prototype;
		// own descriptors of HTMLElement.prototype (normally none: these are inherited from Element.prototype)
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
			assert.deepEqual([...target.querySelectorAll('li')].map((li) => li.textContent), ['3', '2', '1']);
			const [li3, li2, li1] = target.querySelectorAll('li');
			raf.tick(50);
			const dy = (li) => {
				const m = /translate\(\s*([-\d.]+)px,\s*([-\d.]+)px\s*\)/.exec(li.style.transform);
				assert.ok(m, 'transform of ' + li.textContent + ': ' + li.style.transform);
				assert.ok(Math.abs(Number(m[1])) < 1e-6, 'no horizontal movement');
				return Number(m[2]);
			};
			// item 1 moved from top 0 to top 40: it starts 40px above its new position
			assert.ok(Math.abs(dy(li1) + 20) < 1, 'item 1 half way: ' + dy(li1));
			assert.ok(Math.abs(dy(li3) - 20) < 1, 'item 3 half way: ' + dy(li3));
			// item 2 did not move: it is not animated
			assert.equal(li2.style.transform, '');
			raf.tick(101);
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
