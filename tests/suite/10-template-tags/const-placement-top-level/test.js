import { defineTest } from '#harness';

export default defineTest({
	spec: ["const.placement"],
	description: "A const tag at the top level of the root fragment is rejected",
	kind: "compile-error",
	error: {"code":"const_tag_invalid_placement"}
});
