import { defineTest } from '#harness';

export default defineTest({
	spec: ["html.autoclose.end-tag-error","markup.error.element-unclosed"],
	description: "A block continuation does not implicitly close an element; the block close tag is then unexpected",
	kind: "compile-error",
	error: {"code":"block_unexpected_close"}
});
