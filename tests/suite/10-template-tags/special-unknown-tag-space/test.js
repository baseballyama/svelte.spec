import { defineTest } from '#harness';

export default defineTest({
	spec: ["render.special.unknown-tag"],
	description: "White space between @ and the tag name is rejected with expected_tag",
	kind: "compile-error",
	error: {"code":"expected_tag"}
});
