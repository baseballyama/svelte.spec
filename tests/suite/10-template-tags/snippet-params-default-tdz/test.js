import { defineTest } from '#harness';

export default defineTest({
	spec: ["snippet.params.defaults-tdz"],
	description: "A default value that reads a later parameter throws a ReferenceError, as for ECMAScript formal parameters (client; caught by a boundary)",
	kind: "runtime",
	modes: ["client"],
	compileOptions: {"dev":false},
	html: "",

	test({ assert, logs }) {
		assert.deepEqual(logs, ['ReferenceError']);
	}
});
