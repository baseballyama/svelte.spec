import { defineTest } from '#harness';

export default defineTest({
	spec: ["render.special.name-whitespace"],
	description: "@render immediately followed by ( is rejected with expected_whitespace",
	kind: "compile-error",
	error: {"code":"expected_whitespace"}
});
