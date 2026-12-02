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
	description: "Legacy mode: removing the last item of a keyed each block whose items use animate:flip (without an outro) removes it at once (ported from runtime-legacy/animation-flip-2)",
	html: '<button>Remove last</button><div class="list"><label>write some docs</label><label>start writing JSConf talk</label><label>buy some milk</label></div>',
	kind: "runtime",
	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.querySelector('.list').innerHTML, '<label>write some docs</label><label>start writing JSConf talk</label>');
	},
});
