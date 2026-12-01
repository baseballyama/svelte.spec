import { defineTest } from '#harness';

export default defineTest({
	spec: ["const.runes-in-initializer"],
	description: "A $effect.pre call as a const tag initializer is rejected",
	kind: "compile-error",
	error: {"code":"effect_invalid_placement"}
});
