import { defineTest } from '#harness';

export default defineTest({
	spec: ["snippet.value.direct-call"],
	description: "In development mode, calling a snippet directly with arguments that are not getters throws invalid_snippet_arguments (server mode is excluded: the call happens in an event handler, which the server never runs)",
	kind: "runtime",
	modes: ["client", "hydrate"],
	compileOptions: {"dev":true},
	runtimeError: "invalid_snippet_arguments",

	test({ target, flushSync }) {
		target.querySelector('button').click();
		flushSync();
	}
});
