import { defineTest } from '#harness';

export default defineTest({
	spec: ["debug.log.uncloneable", "debug.log"],
	description: "In development mode, a debug tag argument that cannot be cloned emits state_snapshot_uncloneable, and the logged property keeps the function",
	kind: "runtime",
	modes: ["client", "hydrate"],
	compileOptions: {"dev":true},
	runtimeWarnings: ["state_snapshot_uncloneable"],

	test({ assert, logs }) {
		assert.equal(logs.length, 1);
		assert.equal(typeof logs[0].fn, 'function');
	}
});
