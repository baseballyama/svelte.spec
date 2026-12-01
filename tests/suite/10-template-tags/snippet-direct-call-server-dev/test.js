import { defineTest } from '#harness';

export default defineTest({
	spec: ["snippet.value.direct-call"],
	description: "In development mode, calling a snippet directly from the instance script during server rendering throws invalid_snippet_arguments",
	kind: "ssr",
	compileOptions: {"dev":true},
	runtimeError: "invalid_snippet_arguments"
});
