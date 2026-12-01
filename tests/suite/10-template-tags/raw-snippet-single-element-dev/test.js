import { defineTest } from '#harness';

export default defineTest({
	spec: ["snippet.raw.single-element"],
	description: "In development mode a raw snippet whose HTML has more than one node emits invalid_raw_snippet_render; only the first node is inserted",
	kind: "runtime",
	modes: ["client"],
	compileOptions: {"dev":true},
	html: "<div><i>a</i></div>",
	runtimeWarnings: ["invalid_raw_snippet_render"]
});
