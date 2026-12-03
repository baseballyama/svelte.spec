import { defineTest } from '#harness';

export default defineTest({
	spec: ["snippet.raw.single-element"],
	description: "In development mode a raw snippet whose HTML has more than one node emits invalid_raw_snippet_render; only the first node is inserted. The server outputs the whole string (snippet.raw.server). Hydrate mode is excluded: the server output has more than one node, so what hydration adopts is outside this requirement and the reference also reports hydration_mismatch",
	kind: "runtime",
	modes: ["client", "server"],
	compileOptions: {"dev":true},
	html: "<div><i>a</i></div>",
	ssrHtml: "<div><i>a</i><i>b</i></div>",
	runtimeWarnings: ["invalid_raw_snippet_render"]
});
