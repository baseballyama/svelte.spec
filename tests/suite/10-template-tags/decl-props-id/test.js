import { defineTest } from '#harness';

export default defineTest({
	spec: ["decl.runes"],
	description: "$props.id() in a declaration tag is rejected",
	kind: "compile-error",
	error: {"code":"props_id_invalid_placement"}
});
