import { defineTest } from '#harness';

export default defineTest({
	spec: ["snippet.duplicate"],
	description: "Two snippet blocks with the same name in one fragment are rejected",
	kind: "compile-error",
	error: {"code":"declaration_duplicate"}
});
