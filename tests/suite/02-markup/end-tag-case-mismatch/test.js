import { defineTest } from '#harness';

export default defineTest({
	spec: ["markup.element.end-tag-case","html.autoclose.end-tag-error"],
	description: "End tag names are case-sensitive",
	kind: "compile-error",
	error: {"code":"element_invalid_closing_tag"}
});
