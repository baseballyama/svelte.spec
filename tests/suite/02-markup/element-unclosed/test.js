import { defineTest } from '#harness';

export default defineTest({
	spec: ["markup.error.element-unclosed","html.autoclose.unclosed"],
	description: "An element still open at the end of the source text is rejected",
	kind: "compile-error",
	error: {"code":"element_unclosed"}
});
