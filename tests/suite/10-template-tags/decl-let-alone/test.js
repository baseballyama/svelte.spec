import { defineTest } from '#harness';

export default defineTest({
	spec: ["decl.syntax"],
	description: "A tag consisting of let alone is rejected",
	kind: "compile-error",
	error: {"code":"js_parse_error"}
});
