import { defineTest } from '#harness';

export default defineTest({
	spec: ["markup.expression-tag.reserved-start"],
	description: "`{#` starts a block, not an expression tag",
	kind: "compile-error",
	error: {"code":"expected_block_type"}
});
