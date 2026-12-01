import { defineTest } from '#harness';

export default defineTest({
	spec: ["snippet.value.stringify", "snippet.props.children"],
	description: "In development mode, writing the implicit children snippet in an expression tag of the child component throws snippet_without_render_tag, on the client and on the server",
	kind: "runtime",
	compileOptions: {"dev":true},
	runtimeError: "snippet_without_render_tag"
});
