import { defineTest } from '#harness';

export default defineTest({
	spec: ["decl.invalid-type"],
	description: "An identifier that starts with var followed by an identifier part ($) is an expression, not a declaration",
	kind: "compile",
	warnings: []
});
