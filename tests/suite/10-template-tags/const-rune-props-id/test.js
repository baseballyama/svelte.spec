import { defineTest } from '#harness';

export default defineTest({
	spec: ["const.runes-in-initializer"],
	description: "$props.id() as the initializer of a const tag is rejected, although it is allowed at the top level of the instance script",
	kind: "compile-error",
	compileOptions: {"runes":true},
	error: {"code":"props_id_invalid_placement"}
});
