import { defineTest } from '#harness';

export default defineTest({
	spec: ["const.cycle"],
	description: "A cycle through three const tags is rejected",
	kind: "compile-error",
	compileOptions: {"runes":false},
	error: {"code":"const_tag_cycle"}
});
