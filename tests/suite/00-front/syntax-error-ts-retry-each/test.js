import { defineTest } from '#harness';

export default defineTest({
	spec: ["notation.syntax-error.ts-retry","notation.syntax-error.js-parse-error"],
	description: "Without lang=\"ts\", a type annotation on an each context fails, and the source parses as TypeScript, so the code is js_parse_error rather than expected_token",
	kind: "compile-error",
	compileOptions: {"runes":true},
	error: {"code":"js_parse_error"}
});
