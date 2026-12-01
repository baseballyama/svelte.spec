import { defineTest } from '#harness';

export default defineTest({
	spec: ["source.style.eof","source.static-attribute.eof"],
	description: "The source text ends inside the start tag of a top-level style",
	kind: "compile-error",
	error: {"code":"unexpected_eof"},
});
