import { defineTest } from '#harness';

export default defineTest({
	spec: ["options.element.eof","markup.error.unexpected-eof"],
	description: "The source text ends after the identifier of a shorthand attribute of <svelte:options>: the missing } is reported",
	kind: "compile-error",
	error: {"code":"expected_token"}
});
