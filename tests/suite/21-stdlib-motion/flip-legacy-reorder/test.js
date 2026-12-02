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
	spec: ["lib.animate.flip.directive"],
	description: "Legacy mode: animate:flip with its defaults on a reversed keyed each block leaves the items in the new order, with their bindings (the original sample starts with a checked item; here it is checked by a click, ported from runtime-legacy/animation-flip)",
	html: '<button>Shuffle</button><div class="list"><label><input type="checkbox"> write some docs</label><label><input type="checkbox"> start writing JSConf talk</label><label><input type="checkbox"> buy some milk</label></div>',
	kind: "runtime",
	test({ target, assert, flushSync }) {
		const inputs = target.querySelectorAll('input');
		inputs[2].click();
		flushSync();
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(
			target.querySelector('.list').innerHTML,
			'<label><input type="checkbox"> buy some milk</label><label><input type="checkbox"> start writing JSConf talk</label><label><input type="checkbox"> write some docs</label>'
		);
		assert.deepEqual([...target.querySelectorAll('input')].map((i) => i.checked), [true, false, false]);
	},
});
