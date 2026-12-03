import { defineTest } from '#harness';

export default defineTest({
	spec: ["snippet.props.const-reference"],
	description: "Without experimental.async, a snippet prop that references a const tag of the implicit children content compiles, and rendering it throws a ReferenceError (client; caught by a boundary; server rendering throws, which snippet-prop-const-reference-server checks, so hydrate cannot start)",
	kind: "runtime",
	modes: ["client"],
	compileOptions: {"dev":false},
	html: "<button>inc</button>",

	test({ assert, logs }) {
		assert.deepEqual(logs, ['ReferenceError']);
	}
});
