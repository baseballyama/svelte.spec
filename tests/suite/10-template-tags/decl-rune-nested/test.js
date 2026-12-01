import { defineTest } from '#harness';

export default defineTest({
	spec: ["decl.runes"],
	description: "A $state call nested in a larger initializer expression is rejected",
	kind: "compile-error",
	error: {"code":"state_invalid_placement"}
});
