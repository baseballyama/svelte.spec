import { defineTest } from '#harness';

export default defineTest({
	spec: ["snippet.syntax.name"],
	description: "A snippet name that does not start with an identifier is rejected with expected_identifier",
	kind: "compile-error",
	error: {"code":"expected_identifier"}
});
