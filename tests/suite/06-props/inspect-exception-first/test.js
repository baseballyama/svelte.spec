import { defineTest } from '#harness';

export default defineTest({
	spec: ["inspect.exception"],
	description: "After a first evaluation that threw, the first call of the callback has the type \"init\" (development mode; the server does not track state)",
	kind: "runtime",
	modes: ["client"],
	compileOptions: {"dev":true},
	test({ target, assert, flushSync, logs }) {
		for (const b of target.querySelectorAll('button')) {
			b.click();
			flushSync();
		}
		assert.deepEqual(logs, [['init', 1], ['update', 2]]);
	}
});
