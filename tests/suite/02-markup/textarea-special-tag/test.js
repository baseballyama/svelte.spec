import { defineTest } from '#harness';

export default defineTest({
	spec: ["markup.textarea.block"],
	description: "A special tag inside textarea content is rejected",
	kind: "compile-error",
	error: {"code":"tag_invalid_placement"}
});
