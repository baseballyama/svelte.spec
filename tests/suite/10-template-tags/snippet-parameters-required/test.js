import { defineTest } from '#harness';

export default defineTest({
	spec: ["snippet.syntax.parameters-required"],
	description: "A snippet block without a parameter list is rejected with expected_token",
	kind: "compile-error",
	error: {"code":"expected_token"}
});
