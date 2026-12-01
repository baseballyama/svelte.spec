import { defineTest } from '#harness';

export default defineTest({
	spec: ["notation.external.bracket-matching.unterminated-string"],
	description: "A template literal that is not closed before the end of the text during bracket matching is rejected with unterminated_string_constant",
	kind: "compile-error",
	compileOptions: {"runes":true},
	error: {"code":"unterminated_string_constant"}
});
