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
export default defineTest({
	spec: ["lib.transition.directive"],
	description: "transition:fade fades an element out and in, with opacity t * o",
	modes: ["client","server","hydrate"],
	html: "<button>toggle</button><p>hello</p>",
	kind: "runtime",
	test({ target, assert, flushSync, raf }) {
		const [button] = target.querySelectorAll('button');
		button.click();
		flushSync();
		const p = target.querySelector('p');
		// a quarter of the outro: t runs from 1 to 0, so t = 0.75 (not the half-way point, where an outro played
		// backwards would look the same)
		raf.tick(25);
		close(assert, Number(p.style.opacity), 0.75, 'outro a quarter of the way');
		raf.tick(101);
		assert.equal(target.querySelector('p'), null);
		button.click();
		flushSync();
		const p2 = target.querySelector('p');
		raf.tick(126);
		close(assert, Number(p2.style.opacity), 0.25, 'intro a quarter of the way');
		raf.tick(300);
		assert.htmlEqual(target.innerHTML, '<button>toggle</button><p>hello</p>');
	},
});
