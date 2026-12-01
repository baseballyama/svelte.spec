import { defineTest } from '#harness';

export default defineTest({
	spec: ["options.element.unclosed"],
	description: "Content after an unclosed svelte:options start tag is its content; the code is still block_unclosed",
	kind: "compile-error",
	error: {"code":"block_unclosed"},
});
