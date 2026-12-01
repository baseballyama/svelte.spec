import { defineTest } from '#harness';

export default defineTest({
	spec: ["decl.placement"],
	description: "A declaration tag inside title is rejected: title may only contain text and expression tags",
	kind: "compile-error",
	compileOptions: {"runes":true},
	error: {"code":"title_invalid_content"}
});
