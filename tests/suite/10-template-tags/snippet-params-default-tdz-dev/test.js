import { defineTest } from '#harness';

export default defineTest({
	spec: ["snippet.params.defaults-tdz"],
	description: "A default value that reads a later parameter throws a ReferenceError, as for ECMAScript formal parameters (client, development mode; caught by a boundary; server rendering throws, so server and hydrate modes cannot render the component)",
	kind: "runtime",
	modes: ["client"],
	compileOptions: {"dev":true},
	html: "",

	test({ assert, logs }) {
		assert.deepEqual(logs, ['ReferenceError']);
	}
});
