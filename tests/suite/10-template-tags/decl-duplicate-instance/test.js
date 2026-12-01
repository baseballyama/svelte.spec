import { defineTest } from '#harness';

export default defineTest({
	spec: ["decl.syntax"],
	description: "A top-level declaration tag may not redeclare an instance script binding",
	kind: "compile-error",
	error: {"code":"declaration_duplicate"}
});
