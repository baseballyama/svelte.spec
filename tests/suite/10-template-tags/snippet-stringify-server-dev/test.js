import { defineTest } from '#harness';

export default defineTest({
	spec: ["snippet.value.stringify"],
	description: "In development mode, server rendering of a snippet in an expression tag throws snippet_without_render_tag",
	kind: "ssr",
	compileOptions: {"dev":true},
	runtimeError: "snippet_without_render_tag"
});
