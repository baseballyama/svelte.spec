import { defineTest } from '#harness';

export default defineTest({
	spec: ["decl.invalid-type"],
	description: "A TypeScript const enum in a tag is rejected",
	kind: "compile-error",
	error: {"code":"declaration_tag_invalid_type"}
});
