import { defineTest } from '#harness';

export default defineTest({
	spec: ["decl.legacy"],
	description: "An export specifier of a let binding marks the component as legacy",
	kind: "compile-error",
	error: {"code":"declaration_tag_no_legacy_mode"}
});
