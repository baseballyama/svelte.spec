import { defineTest } from '#harness';

export default defineTest({
	spec: ["decl.legacy"],
	description: "A declaration tag with runes: false is rejected",
	kind: "compile-error",
	compileOptions: {"runes":false},
	error: {"code":"declaration_tag_no_legacy_mode"}
});
