import { defineTest } from '#harness';

export default defineTest({
	spec: ["source.ts.other-values","notation.syntax-error.ts-retry"],
	description: "Near miss: the text is not TypeScript either, so the code of the original syntax error (expected_token) is kept",
	kind: "compile-error",
	error: {"code":"expected_token"},
});
