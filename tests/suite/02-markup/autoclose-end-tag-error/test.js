import { defineTest } from '#harness';

export default defineTest({
	spec: ["html.autoclose.end-tag-error"],
	description: "An end tag that matches no open element is rejected",
	kind: "compile-error",
	error: {"code":"element_invalid_closing_tag"}
});
