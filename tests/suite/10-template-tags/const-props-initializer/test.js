import { defineTest } from '#harness';

export default defineTest({
	spec: ["const.runes-in-initializer"],
	description: "A $props call as const tag initializer is rejected",
	kind: "compile-error",
	error: {"code":"props_invalid_placement"}
});
