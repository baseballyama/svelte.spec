import { defineTest } from '#harness';

export default defineTest({
	spec: ["decl.invalid-type"],
	description: "An enum declaration tag is rejected",
	kind: "compile-error",
	error: {"code":"declaration_tag_invalid_type"}
});
