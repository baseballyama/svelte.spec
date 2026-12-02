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
	spec: ["lib.transition.directive","lib.transition.fade.css"],
	description: "Legacy mode: transition:fade fades an element out to 0 and back in to its computed opacity",
	html: '<button>toggle</button><p style="opacity: 0.5">hello</p>',
	kind: "runtime",
	test({ target, assert, flushSync, raf }) {
		const [button] = target.querySelectorAll('button');
		button.click();
		flushSync();
		const p = target.querySelector('p');
		raf.tick(50);
		assert.ok(Math.abs(Number(p.style.opacity) - 0.25) < 0.01, 'outro half way: ' + p.style.opacity);
		raf.tick(101);
		assert.equal(target.querySelector('p'), null);
		button.click();
		flushSync();
		const p2 = target.querySelector('p');
		raf.tick(151);
		assert.ok(Math.abs(Number(p2.style.opacity) - 0.25) < 0.01, 'intro half way: ' + p2.style.opacity);
		raf.tick(300);
		assert.equal(target.querySelector('p'), p2);
	},
});
