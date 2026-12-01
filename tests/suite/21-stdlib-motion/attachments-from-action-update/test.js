import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.attachments.from-action.update","lib.attachments.from-action.untracked"],
	description: "With an update function, a change of a signal read by fn calls update with the new value; signals read by the action itself do not re-apply the attachment",
	html: "<button>count</button><button>other</button><div></div>",
	kind: "runtime",
	test({ target, assert, logs, flushSync }) {
		const [count, other] = target.querySelectorAll('button');
		assert.deepEqual(logs, ['action 0 0']);
		count.click();
		flushSync();
		assert.deepEqual(logs, ['action 0 0', 'update 1']);
		other.click();
		flushSync();
		assert.deepEqual(logs, ['action 0 0', 'update 1']);
		count.click();
		flushSync();
		assert.deepEqual(logs, ['action 0 0', 'update 1', 'update 2']);
	},
});
