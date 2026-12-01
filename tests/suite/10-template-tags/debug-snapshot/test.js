import { defineTest } from '#harness';

export default defineTest({
	spec: ["debug.log"],
	description: "The logged values are snapshots, not state proxies: later changes do not affect an earlier log entry",
	kind: "runtime",
	modes: ["client"],

	test({ target, assert, flushSync, logs }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, [{ list: [1] }, { list: [1, 2] }]);
	}
});
