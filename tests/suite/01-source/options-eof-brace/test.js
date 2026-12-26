import { defineTest } from '#harness';

export default defineTest({
	spec: ["options.element.eof","markup.error.unexpected-eof"],
	description: "The source text ends after a { in the start tag of <svelte:options>",
	kind: "compile-error",
	error: {"code":"attribute_empty_shorthand"}
});
