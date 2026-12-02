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
	spec: ["lib.transition.directive","lib.transition.scale.css"],
	description: "transition:scale in a key block: when the key changes the old element scales out while the new one scales in from start",
	html: "<button>next</button><p>0</p>",
	kind: "runtime",
	test({ target, assert, flushSync, raf }) {
		target.querySelector('button').click();
		flushSync();
		const ps = target.querySelectorAll('p');
		assert.equal(ps.length, 2);
		raf.tick(50);
		for (const p of ps) {
			const m = /scale\(\s*([-\d.]+)\s*\)/.exec(p.style.transform);
			assert.ok(m && Math.abs(Number(m[1]) - 0.75) < 0.02, p.textContent + ': ' + p.style.transform);
		}
		raf.tick(101);
		assert.htmlEqual(target.innerHTML, '<button>next</button><p>1</p>');
	},
});
