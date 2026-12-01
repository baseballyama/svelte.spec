import { defineTest } from '#harness';

export default defineTest({
	spec: ["const.cycle"],
	description: "In legacy mode cyclic const tags are rejected",
	kind: "compile-error",
	compileOptions: {"runes":false},
	error: {"code":"const_tag_cycle"}
});
