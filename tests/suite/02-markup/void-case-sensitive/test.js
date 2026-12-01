import { defineTest } from '#harness';

export default defineTest({
	spec: ["markup.void.case-sensitive","markup.error.element-unclosed"],
	description: "`bR` is not a void element name, so it needs an end tag",
	kind: "compile-error",
	error: {"code":"element_unclosed"}
});
