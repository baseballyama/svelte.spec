import { defineTest } from '#harness';

export default defineTest({
	spec: ["snippet.raw.single-element"],
	description: "In development mode a raw snippet whose trimmed HTML is empty emits invalid_raw_snippet_render (expected failure: the reference throws a TypeError). Client only: the warning is about HTML that the client creates",
	kind: "runtime",
	modes: ["client"],
	level: "diagnostic",
	compileOptions: {"dev":true},
	runtimeWarnings: ["invalid_raw_snippet_render"]
});
