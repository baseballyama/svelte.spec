import { defineTest } from '#harness';

export default defineTest({
	spec: ["const.placement"],
	description: "A const tag directly inside svelte:self content is rejected",
	kind: "compile-error",
	compileOptions: {"runes":false},
	error: {"code":"const_tag_invalid_placement"}
});
