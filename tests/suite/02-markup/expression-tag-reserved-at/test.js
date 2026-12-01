import { defineTest } from '#harness';

export default defineTest({
	spec: ["markup.expression-tag.reserved-start"],
	description: "`{@` starts a special tag, not an expression tag",
	kind: "compile-error",
	error: {"code":"expected_tag"}
});
