import { defineTest } from '#harness';

export default defineTest({
	spec: ["render.special.name-whitespace"],
	description: "{@html} without white space and expression is rejected with expected_whitespace",
	kind: "compile-error",
	error: {"code":"expected_whitespace"}
});
