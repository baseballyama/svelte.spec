import { defineTest } from '#harness';

export default defineTest({
	spec: ["inspect.deep","state.snapshot.date"],
	description: "A change of a SvelteDate inside an inspected state proxy causes an \"update\" call: the snapshot reads the time value with getTime (development mode; the server does not track state)",
	kind: "runtime",
	modes: ["client"],
	compileOptions: {"dev":true},
	test({ target, assert, flushSync, logs }) {
		for (const b of target.querySelectorAll('button')) {
			b.click();
			flushSync();
		}
		assert.deepEqual(logs, [['init', 0], ['update', 1000]]);
	}
});
