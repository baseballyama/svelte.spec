import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.attachments.from-action.no-update","lib.attachments.from-action.untracked"],
	description: "Without an update function, fn is called (at least once) before the action and not again after the action, and changes of the signals read by fn do nothing",
	html: "<button>count</button><div></div>",
	kind: "runtime",
	test({ target, assert, logs, flushSync }) {
		// how many times fn is called before the action is implementation-defined (Annex E): at least once
		const initial = [...logs];
		assert.ok(initial.length >= 2, 'fn and the action are called: ' + JSON.stringify(initial));
		assert.equal(initial[initial.length - 1], 'action 0', 'the action is called last: ' + JSON.stringify(initial));
		assert.ok(initial.slice(0, -1).every((l) => l === 'fn'), 'only fn is called before the action: ' + JSON.stringify(initial));
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, initial, 'nothing is called after the action');
	},
});
