import { defineTest } from '#harness';

export default defineTest({
	spec: ["attr.syntax.quote-without-equals"],
	description: "A quote after an attribute name and white space is rejected",
	kind: "compile-error",
	error: {"code":"expected_token"}
});
