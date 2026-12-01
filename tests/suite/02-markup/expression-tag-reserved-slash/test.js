import { defineTest } from '#harness';

export default defineTest({
	spec: ["markup.expression-tag.reserved-start"],
	description: "`{/` not followed by `/` or `*` closes a block; it is never a regular expression",
	kind: "compile-error",
	error: {"code":"block_unexpected_close"}
});
