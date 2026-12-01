import { defineTest } from '#harness';

export default defineTest({
	spec: ["markup.error.block-close-in-element"],
	description: "A block continuation does not implicitly close an element; the block close tag is then unexpected",
	kind: "compile-error",
	error: {"code":"block_unexpected_close"}
});
