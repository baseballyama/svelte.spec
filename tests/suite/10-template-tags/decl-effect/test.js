import { defineTest } from '#harness';

export default defineTest({
	spec: ["decl.runes"],
	description: "$effect() as a declaration tag initializer is rejected",
	kind: "compile-error",
	error: {"code":"effect_invalid_placement"}
});
