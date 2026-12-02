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
	spec: ["lib.transition.directive","lib.transition.fly.css"],
	description: "transition:fly on keyed each items: an inserted item flies in from (x, y) and a removed item flies out, then is removed",
	html: "<button>add</button><button>remove</button><ul><li>1</li></ul>",
	kind: "runtime",
	test({ target, assert, flushSync, raf }) {
		const [add, remove] = target.querySelectorAll('button');
		add.click();
		flushSync();
		const [, li2] = target.querySelectorAll('li');
		raf.tick(50);
		const m = /translate\(\s*([-\d.]+)px,\s*([-\d.]+)em\s*\)/.exec(li2.style.transform);
		assert.ok(m, 'transform ' + li2.style.transform);
		assert.ok(Math.abs(Number(m[1]) - 50) < 2, 'x half way: ' + m[1]);
		assert.ok(Math.abs(Number(m[2]) - 1) < 0.05, 'y half way: ' + m[2]);
		assert.ok(Math.abs(Number(li2.style.opacity) - 0.5) < 0.02, 'opacity half way: ' + li2.style.opacity);
		raf.tick(150);
		assert.equal(li2.style.transform, '');
		remove.click();
		flushSync();
		const li1 = target.querySelector('li');
		raf.tick(200);
		const o = /translate\(\s*([-\d.]+)px/.exec(li1.style.transform);
		assert.ok(o && Math.abs(Number(o[1]) - 50) < 2, 'outro half way: ' + li1.style.transform);
		raf.tick(300);
		assert.htmlEqual(target.innerHTML, '<button>add</button><button>remove</button><ul><li>2</li></ul>');
	},
});
