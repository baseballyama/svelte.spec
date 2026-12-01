import { defineTest } from '#harness';

export default defineTest({
	spec: ["source.ts.other-values","notation.syntax-error.ts-retry"],
	description: "Without lang=\"ts\", a TypeScript assertion in a template expression is rejected with js_parse_error (the code that would otherwise be expected_token is changed by the TypeScript retry rule)",
	kind: "compile-error",
	error: {"code":"js_parse_error"},
});
