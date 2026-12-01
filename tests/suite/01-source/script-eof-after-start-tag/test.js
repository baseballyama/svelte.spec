import { defineTest } from '#harness';

export default defineTest({
	spec: ["source.script.eof"],
	description: "The source text (after trimming) ends right after the > of a top-level script start tag: unexpected_eof, not element_unclosed",
	kind: "compile-error",
	error: {"code":"unexpected_eof"},
});
