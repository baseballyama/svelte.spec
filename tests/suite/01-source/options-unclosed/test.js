import { defineTest } from '#harness';

export default defineTest({
	spec: ["options.element.unclosed"],
	description: "A svelte:options start tag that is not self-closing and has no end tag",
	kind: "compile-error",
	error: {"code":"block_unclosed"},
});
