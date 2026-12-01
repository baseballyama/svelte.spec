import { defineTest } from '#harness';

export default defineTest({
	spec: ["const.placement"],
	description: "A const tag directly inside svelte:element without a slot attribute is rejected",
	kind: "compile-error",
	error: {"code":"const_tag_invalid_placement"}
});
