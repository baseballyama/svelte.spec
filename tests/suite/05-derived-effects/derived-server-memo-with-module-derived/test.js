import { defineTest } from '#harness';

export default defineTest({
	spec: ["derived.server.memo","derived.server.outside-render","derived.memo","derived.read.current"],
	description: "A derived at the top level of a module reflects writes made during the initialization of a component, on the client and on the server; a derived created by the component and read twice is evaluated once (ported from runtime-runes/derived-server-memoization, without the implementation-defined count of server evaluations of the module derived)",
	kind: "runtime",
	test({ assert, logs }) {
		assert.deepEqual(logs, [0, 2, 0, 0, { local_count: 1 }]);
	},
	testServer({ assert, logs }) {
		assert.deepEqual(logs, [0, 2, 0, 0, { local_count: 1 }]);
	}
});
