import { defineTest } from '#harness';

export default defineTest({
	spec: ["decl.invalid-type"],
	description: "{var} is rejected",
	kind: "compile-error",
	error: {"code":"declaration_tag_invalid_type"}
});
