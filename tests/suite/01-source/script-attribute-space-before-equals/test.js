import { defineTest } from '#harness';

export default defineTest({
	spec: ["source.static-attribute.space-before-equals"],
	description: "White space between a static attribute name and = is a syntax error",
	kind: "compile-error",
	error: {"code":"expected_token"},
});
