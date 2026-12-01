import { defineTest } from '#harness';

export default defineTest({
	spec: ["decl.legacy"],
	description: "A declaration tag in a component marked as legacy by export let is rejected",
	kind: "compile-error",
	error: {"code":"declaration_tag_no_legacy_mode"}
});
