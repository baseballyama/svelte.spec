import { defineTest } from '#harness';

export default defineTest({
	spec: ["decl.runes"],
	description: "$bindable() in a declaration tag is rejected",
	kind: "compile-error",
	error: {"code":"bindable_invalid_location"}
});
