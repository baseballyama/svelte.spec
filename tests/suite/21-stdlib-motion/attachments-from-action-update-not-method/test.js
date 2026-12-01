import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.attachments.from-action.not-method"],
	description: "update is not called as a method of the object returned by the action",
	html: "<button>count</button><div></div>",
	kind: "runtime",
	test({ target, assert, logs, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, [['update', 1, false]]);
	},
});
