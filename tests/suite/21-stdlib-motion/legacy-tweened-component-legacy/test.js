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
	spec: ["lib.motion.legacy.tweened.store","lib.motion.legacy.tweened.frames"],
	description: "Legacy mode: a tweened store read with $ in the template is updated in each frame of a movement started from an event handler",
	compileOptions: { runes: false },
	html: "<button>go</button><p>0</p>",
	kind: "runtime",
	test({ target, assert, flushSync, raf }) {
		const p = target.querySelector('p');
		target.querySelector('button').click();
		flushSync();
		assert.equal(p.textContent, '0');
		raf.tick(25);
		closeText(assert, p.textContent, [25], 'at 25');
		raf.tick(75);
		closeText(assert, p.textContent, [75], 'at 75');
		raf.tick(101);
		assert.equal(p.textContent, '100');
	},
});
