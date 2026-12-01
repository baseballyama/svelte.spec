import { defineTest } from '#harness';

export default defineTest({
	spec: ["decl.invalid-type", "decl.syntax.not-declaration"],
	description: "Expressions that start with the identifier type are expression tags",
	kind: "compile",
	warnings: []
});
