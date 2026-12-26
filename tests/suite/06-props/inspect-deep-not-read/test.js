import { defineTest } from '#harness';

export default defineTest({
	spec: ["inspect.deep"],
	description: "State in a field of a class instance, state inside an entry of a Map and a property of an array other than its elements are not read by the snapshot, so a change causes no \"update\" call; a change of an element does (development mode; the server does not track state)",
	kind: "runtime",
	modes: ["client"],
	compileOptions: {"dev":true},
	test({ target, assert, flushSync, logs }) {
		for (const b of target.querySelectorAll('button')) {
			b.click();
			flushSync();
		}
		assert.deepEqual(logs, ['box init', 'map init', 'list init', 'list update']);
	}
});
