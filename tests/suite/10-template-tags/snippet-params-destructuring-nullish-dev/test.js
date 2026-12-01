import { defineTest } from '#harness';

export default defineTest({
	spec: ["snippet.params.destructuring-nullish", "snippet.params.destructuring"],
	description: "Reading a name of a destructuring parameter whose argument is missing or null throws a TypeError (client in development mode, caught by boundaries; the server throws the TypeError out of render)",
	kind: "runtime",
	modes: ["client"],
	compileOptions: {"dev":true},
	html: "",

	test({ assert, logs }) {
		assert.deepEqual(logs, ['TypeError', 'TypeError']);
	}
});
