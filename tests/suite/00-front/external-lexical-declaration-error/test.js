import { defineTest } from '#harness';

export default defineTest({
	spec: ["notation.external.lexical-declaration.error"],
	description: "A declaration tag whose declaration fails to parse before the end of the source text is rejected with js_parse_error",
	kind: "compile-error",
	compileOptions: {"runes":true},
	error: {"code":"js_parse_error"}
});
