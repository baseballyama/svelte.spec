import { defineTest } from '#harness';

export default defineTest({
	spec: ["html.autoclose.end-tag-error"],
	description: "An end tag cannot close an element outside the enclosing block",
	kind: "compile-error",
	error: {"code":"element_invalid_closing_tag"}
});
