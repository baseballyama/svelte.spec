import { defineTest } from '#harness';

export default defineTest({
	spec: ["html.autoclose.unclosed"],
	description: "Reaching the end of the source text does not implicitly close an li element",
	kind: "compile-error",
	error: {"code":"element_unclosed"}
});
