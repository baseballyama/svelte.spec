import { defineTest } from '#harness';

export default defineTest({
	spec: ["options.element.unclosed"],
	description: "An unclosed element in the content of an unclosed <svelte:options> is reported first",
	kind: "compile-error",
	error: {"code":"element_unclosed"}
});
