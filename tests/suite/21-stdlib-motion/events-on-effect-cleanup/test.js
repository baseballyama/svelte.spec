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
	spec: ["lib.events.on.listener","lib.events.on.remove"],
	description: "The function returned by on, used as an effect teardown, removes a window listener when the effect re-runs, and the effect adds it again",
	html: "<button>toggle</button><p>0</p>",
	kind: "runtime",
	test({ assert, target, flushSync, window }) {
		const p = target.querySelector('p');
		const fire = () => {
			window.dispatchEvent(new window.Event('custom-event'));
			flushSync();
		};
		fire();
		assert.equal(p.textContent, '1');
		target.querySelector('button').click();
		flushSync();
		fire();
		assert.equal(p.textContent, '1');
		target.querySelector('button').click();
		flushSync();
		fire();
		assert.equal(p.textContent, '2');
	},
});
