import { defineTest } from '#harness';

export default defineTest({
	spec: ["options.element.eof","markup.error.unexpected-eof"],
	description: "The source text ends where the expression of an attribute of <svelte:options> begins",
	kind: "compile-error",
	error: {"code":"js_parse_error"}
});
