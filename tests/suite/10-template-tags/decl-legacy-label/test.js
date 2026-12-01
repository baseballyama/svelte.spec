import { defineTest } from '#harness';

export default defineTest({
	spec: ["decl.legacy"],
	description: "A labeled statement other than $: at the top level of the instance script marks the component as legacy",
	kind: "compile-error",
	error: {"code":"declaration_tag_no_legacy_mode"}
});
