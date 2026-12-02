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
	description: "fromAction in a keyed each block: each item's action is created once, only the item whose argument changes is updated, and only a removed item is destroyed",
	html: '<button>bump</button><button>shift</button><button>push</button><p data-id="1">1</p><p data-id="2">2</p>',
	kind: "runtime",
	test({ assert, target, logs, flushSync }) {
		const [bump, shift, push] = target.querySelectorAll('button');
		assert.deepEqual(logs, ['create 1 0', 'create 2 0']);
		bump.click();
		flushSync();
		assert.deepEqual(logs.slice(2), ['update 2 1']);
		shift.click();
		flushSync();
		assert.deepEqual(logs.slice(3), ['destroy 1']);
		push.click();
		flushSync();
		assert.deepEqual(logs.slice(4), ['create 3 0']);
		assert.htmlEqual(target.innerHTML, '<button>bump</button><button>shift</button><button>push</button><p data-id="2">2</p><p data-id="3">3</p>');
	},
});
