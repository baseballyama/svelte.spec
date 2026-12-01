import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.attachments.from-action.no-update","lib.attachments.from-action.untracked"],
	description: "Without an update function, fn is not called again after the action, and changes of the signals read by fn do nothing",
	html: "<button>count</button><div></div>",
	kind: "runtime",
	test({ target, assert, logs, flushSync }) {
		assert.deepEqual(logs, ['fn', 'action 0']);
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['fn', 'action 0']);
	},
});
