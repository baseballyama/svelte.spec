import { defineTest } from '#harness';

export default defineTest({
	spec: ["decl.invalid-type"],
	description: "A tag that starts with type and parses as a labeled statement is rejected",
	kind: "compile-error",
	error: {"code":"declaration_tag_invalid_type"}
});
