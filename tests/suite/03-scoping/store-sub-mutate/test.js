import { defineTest } from '#harness';

export default defineTest({
	spec: ["store.sub.mutate"],
	description: "Assigning a member of a store subscription mutates the current value and calls set with it",
	kind: 'runtime',
	html: "<button>go</button>",

	test({ target, assert, logs, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, [['set', true, 2], ['result', 2]]);
	}
});
