import { defineTest } from '#harness';

export default defineTest({
	spec: ["mode.unmarked.declaration-tag"],
	description: "An instance export specifier naming a let of the module script marks the legacy component",
	kind: "compile-error",
	error: {"code":"declaration_tag_no_legacy_mode"},
});
