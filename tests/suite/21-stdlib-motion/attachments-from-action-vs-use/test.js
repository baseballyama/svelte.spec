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
	spec: ["lib.attachments.from-action.call","lib.attachments.from-action.update","lib.attachments.from-action.destroy"],
	description: "An action applied with fromAction is created, updated and destroyed at the same points as the same action applied with use: (ported from runtime-runes/attachment-from-action)",
	html: '<button data-kind="action"></button><button data-kind="attachment"></button><button></button>',
	kind: "runtime",
	test({ assert, target, logs, flushSync }) {
		const [btn, btn2, btn3] = target.querySelectorAll('button');
		const expected = [['create', 0, 'action'], ['create', 0, 'attachment']];
		assert.deepEqual(logs, expected);
		btn.click();
		btn2.click();
		flushSync();
		expected.push(0, 0);
		assert.deepEqual(logs, expected);
		btn3.click();
		flushSync();
		expected.push(['update', 1, 'action'], ['update', 1, 'attachment']);
		assert.deepEqual(logs, expected);
		btn.click();
		btn2.click();
		flushSync();
		expected.push(1, 1);
		assert.deepEqual(logs, expected);
		btn3.click();
		flushSync();
		expected.push(['destroy', 'action'], ['destroy', 'attachment']);
		assert.deepEqual(logs, expected);
	},
});
