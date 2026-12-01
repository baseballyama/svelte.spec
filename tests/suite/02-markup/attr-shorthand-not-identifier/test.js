import { defineTest } from '#harness';

export default defineTest({
	spec: ["attr.syntax.shorthand-invalid","markup.error.expected-token"],
	description: "A shorthand that is not an identifier is rejected",
	kind: "compile-error",
	error: {"code":"expected_token"}
});
