import { defineTest } from '#harness';

export default defineTest({
	spec: ["render.special.unknown-tag"],
	description: "An unknown name after {@ is rejected with expected_tag",
	kind: "compile-error",
	error: {"code":"expected_tag"}
});
