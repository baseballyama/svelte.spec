import { defineTest } from '#harness';

export default defineTest({
	spec: ["decl.runes"],
	description: "A $effect.pre call as a declaration tag initializer is rejected",
	kind: "compile-error",
	error: {"code":"effect_invalid_placement"}
});
