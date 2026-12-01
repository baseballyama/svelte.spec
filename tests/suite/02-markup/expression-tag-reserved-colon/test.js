import { defineTest } from '#harness';

export default defineTest({
	spec: ["markup.expression-tag.reserved-start"],
	description: "`{:` is a block continuation, not an expression tag",
	kind: "compile-error",
	error: {"code":"block_invalid_continuation_placement"}
});
