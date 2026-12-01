import { defineTest } from '#harness';

export default defineTest({
	spec: ["decl.placement"],
	description: "Inside textarea content a declaration is read as an expression tag and rejected with js_parse_error",
	kind: "compile-error",
	compileOptions: {"runes":true},
	error: {"code":"js_parse_error"}
});
