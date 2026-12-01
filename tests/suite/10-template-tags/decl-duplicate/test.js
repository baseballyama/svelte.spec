import { defineTest } from '#harness';

export default defineTest({
	spec: ["decl.syntax"],
	description: "Two declaration tags declaring the same name in one fragment are rejected",
	kind: "compile-error",
	error: {"code":"declaration_duplicate"}
});
