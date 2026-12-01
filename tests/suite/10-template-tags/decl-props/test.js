import { defineTest } from '#harness';

export default defineTest({
	spec: ["decl.runes"],
	description: "$props() in a declaration tag is rejected",
	kind: "compile-error",
	error: {"code":"props_invalid_placement"}
});
