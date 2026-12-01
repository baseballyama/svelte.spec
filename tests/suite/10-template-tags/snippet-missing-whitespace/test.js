import { defineTest } from '#harness';

export default defineTest({
	spec: ["snippet.syntax.whitespace"],
	description: "#snippet immediately followed by ( is rejected with expected_whitespace",
	kind: "compile-error",
	error: {"code":"expected_whitespace"}
});
