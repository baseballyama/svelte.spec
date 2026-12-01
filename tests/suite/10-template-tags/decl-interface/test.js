import { defineTest } from '#harness';

export default defineTest({
	spec: ["decl.invalid-type"],
	description: "An interface declaration tag is rejected (even without lang=\"ts\")",
	kind: "compile-error",
	error: {"code":"declaration_tag_invalid_type"}
});
