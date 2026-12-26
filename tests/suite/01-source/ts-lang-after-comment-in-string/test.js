import { defineTest } from '#harness';

export default defineTest({
	spec: ["source.ts.lang-attribute"],
	description: "The text <!-- in a string literal begins what R reads as a comment, which hides the start tag with lang=\"ts\"",
	kind: "compile-error",
	error: {"code":"js_parse_error"}
});
