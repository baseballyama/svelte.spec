import { defineTest } from '#harness';

export default defineTest({
	spec: ["decl.invalid-type", "decl.syntax.not-declaration"],
	description: "An expression tag whose identifier starts with var followed by a non-ASCII identifier part is an expression tag",
	kind: "compile",
	warnings: []
});
