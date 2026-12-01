import { defineTest } from '#harness';

export default defineTest({
	spec: ["decl.syntax"],
	description: "Two declarations in one tag are rejected with expected_token",
	kind: "compile-error",
	error: {"code":"expected_token"}
});
