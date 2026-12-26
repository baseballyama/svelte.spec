import { defineTest } from '#harness';

export default defineTest({
	spec: ["inspect.snapshot"],
	description: "The callback receives a new Map whose entries are not copied, while a state proxy passed directly is copied (development mode; the server does not track state)",
	kind: "runtime",
	modes: ["client"],
	compileOptions: {"dev":true},
	test({ target, assert, flushSync, logs }) {
		for (const b of target.querySelectorAll('button')) {
			b.click();
			flushSync();
		}
		assert.deepEqual(logs, [['init', true, true, false]]);
	}
});
