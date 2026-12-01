import { defineTest } from '#harness';

export default defineTest({
	spec: ["notation.external.snippet-parameters.no-ts-type-parameters","notation.syntax-error.ts-retry"],
	description: "Without lang=\"ts\", type parameters followed by annotated parameters parse as TypeScript, so the code is js_parse_error",
	kind: "compile-error",
	compileOptions: {"runes":true},
	error: {"code":"js_parse_error"}
});
