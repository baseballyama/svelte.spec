import { defineTest } from '#harness';

export default defineTest({
	spec: ["snippet.value.stringify"],
	description: "In development mode, writing a snippet in an expression tag throws snippet_without_render_tag",
	kind: "runtime",
	modes: ["client"],
	compileOptions: {"dev":true},
	runtimeError: "snippet_without_render_tag"
});
