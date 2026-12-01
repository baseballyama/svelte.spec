import { defineTest } from '#harness';

export default defineTest({
	spec: ["attr.syntax.quote-without-equals"],
	description: "A quote directly after an attribute name is rejected",
	kind: "compile-error",
	error: {"code":"expected_token"}
});
