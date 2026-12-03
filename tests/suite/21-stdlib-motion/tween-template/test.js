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
	spec: ["lib.motion.tween.reactive","lib.motion.tween.frames"],
	description: "Runes mode: a template expression reading tween.current and tween.target is updated synchronously for target and in each frame for current",
	html: "<button>go</button><p>0 0</p>",
	compileOptions: { runes: true },
	kind: "runtime",
	test({ target, assert, flushSync, raf }) {
		const p = target.querySelector('p');
		target.querySelector('button').click();
		flushSync();
		assert.equal(p.textContent, '0 100');
		raf.tick(40);
		closeText(assert, p.textContent, [40, 100], 'at 40');
		raf.tick(101);
		assert.equal(p.textContent, '100 100');
	},
});
