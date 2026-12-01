import { defineTest } from '#harness';

export default defineTest({
	spec: ["notation.external.lexical-declaration.eof"],
	description: "A declaration tag whose declaration runs to the end of the source text is rejected with unexpected_eof",
	kind: "compile-error",
	compileOptions: {"runes":true},
	error: {"code":"unexpected_eof"}
});
