import { defineTest } from '#harness';

/**
 * Checks that `logs` is `expected` followed by `last` in any order: the relative order of the
 * update of a use: directive and of an action applied with fromAction within one flush is not
 * specified (the order of re-evaluation of a use: parameter and of render effects is
 * implementation-defined, Annex E).
 */
function endsWithUnordered(assert, logs, expected, last) {
	assert.deepEqual(logs.slice(0, expected.length), expected);
	const key = (e) => JSON.stringify(e);
	assert.deepEqual(logs.slice(expected.length).map(key).sort(), last.map(key).sort());
}

export default defineTest({
	spec: ["lib.attachments.from-action.call","lib.attachments.from-action.update","lib.attachments.from-action.destroy"],
	description: "An action applied with fromAction is created, updated and destroyed at the same points as (updates compared without regard to their relative order) the same action applied with use: (ported from runtime-runes/attachment-from-action)",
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
		const updates = [['update', 1, 'action'], ['update', 1, 'attachment']];
		endsWithUnordered(assert, logs, expected, updates);
		expected.push(...logs.slice(expected.length));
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
