import { defineTest } from '#harness';

export default defineTest({
	spec: ["options.element.unclosed"],
	description: "An end tag that closes nothing after an unclosed <svelte:options> is reported first",
	kind: "compile-error",
	error: {"code":"element_invalid_closing_tag"}
});
