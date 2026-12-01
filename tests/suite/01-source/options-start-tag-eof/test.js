import { defineTest } from '#harness';

export default defineTest({
	spec: ["options.element.eof"],
	description: "The source text ends inside the svelte:options start tag",
	kind: "compile-error",
	error: {"code":"unexpected_eof"},
});
