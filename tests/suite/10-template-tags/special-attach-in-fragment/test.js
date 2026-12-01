import { defineTest } from '#harness';

export default defineTest({
	spec: ["render.special.unknown-tag"],
	description: "{@attach} is not a special tag in a fragment",
	kind: "compile-error",
	error: {"code":"expected_tag"}
});
