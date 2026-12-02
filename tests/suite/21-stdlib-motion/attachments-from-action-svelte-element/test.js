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
	spec: ["lib.attachments.from-action.call","lib.attachments.from-action.destroy"],
	description: "fromAction on svelte:element: when the tag changes, the action of the old element is destroyed and the action is called for the new element",
	html: "<button>change</button><div></div>",
	kind: "runtime",
	test({ assert, target, logs, flushSync }) {
		assert.deepEqual(logs, ['create DIV']);
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['create DIV', 'destroy DIV', 'create SECTION']);
		assert.htmlEqual(target.innerHTML, '<button>change</button><section></section>');
	},
});
