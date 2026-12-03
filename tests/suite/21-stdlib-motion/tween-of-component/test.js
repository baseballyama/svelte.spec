import { defineTest } from '#harness';

const EPS = 1e-9;
/** Number comparison with the rounding tolerance of the chapter conventions. */
function close(assert, actual, expected, message = '') {
	assert.equal(typeof actual, 'number', message + ': not a number: ' + actual);
	assert.ok(
		Math.abs(actual - expected) <= EPS * Math.max(1, Math.abs(expected)),
		message + ': ' + actual + ' is not ' + expected
	);
}
/** Compares the space-separated numbers of a text with `expected`, with the tolerance of close(). */
function closeText(assert, text, expected, message = '') {
	const actual = text.split(' ').map(Number);
	assert.equal(actual.length, expected.length, message + ': ' + text);
	expected.forEach((e, i) => close(assert, actual[i], e, message + ' [' + i + '] in ' + JSON.stringify(text)));
}

export default defineTest({
	spec: ["lib.motion.tween.of"],
	description: "Tween.of in a component script: rendered with the initial value (also on the server), the target follows the state and the current value moves over the duration",
	html: "<button>add</button><p>10 10</p>",
	kind: "runtime",
	test({ target, assert, flushSync, raf }) {
		const p = target.querySelector('p');
		target.querySelector('button').click();
		flushSync();
		assert.equal(p.textContent, '20 10');
		raf.tick(50);
		closeText(assert, p.textContent, [20, 15], 'at 50');
		raf.tick(101);
		assert.equal(p.textContent, '20 20');
	},
});
