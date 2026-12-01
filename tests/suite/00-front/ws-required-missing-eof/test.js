import { defineTest } from '#harness';

export default defineTest({
	spec: ["notation.syntax-error.expected-whitespace"],
	description: "Required white space after #if is missing because the source text ends",
	kind: "compile-error",
	compileOptions: {"runes":true},
	error: {"code":"expected_whitespace"}
});
