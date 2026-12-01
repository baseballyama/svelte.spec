import { defineTest } from '#harness';

export default defineTest({
	spec: ["source.script.eof","source.static-attribute.eof"],
	description: "The source text ends inside the start tag of a top-level script",
	kind: "compile-error",
	error: {"code":"unexpected_eof"},
});
