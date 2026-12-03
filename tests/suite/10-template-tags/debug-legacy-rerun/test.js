import { defineTest } from '#harness';

export default defineTest({
	spec: ["debug.legacy-rerun"],
	description: "In legacy mode a debug tag logs again when an argument changes (server mode is excluded: it only logs once, which debug-server checks)",
	kind: "runtime",
	modes: ["client", "hydrate"],
	compileOptions: {"runes":false},

	test({ target, assert, flushSync, logs }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, [{ a: 1 }, { a: 2 }]);
	}
});
