import { defineTest } from '#harness';

export default defineTest({
	spec: ["markup.textarea.block"],
	description: "A block inside textarea content is rejected",
	kind: "compile-error",
	error: {"code":"block_invalid_placement"}
});
