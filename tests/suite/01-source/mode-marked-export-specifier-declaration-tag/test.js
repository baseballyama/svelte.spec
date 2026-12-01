import { defineTest } from '#harness';

export default defineTest({
spec: ["mode.unmarked.declaration-tag"],
	description: "A declaration tag is an error in a legacy component that exports a let binding with a specifier",
	kind: 'compile-error',
	error: { code: "declaration_tag_no_legacy_mode" }
});
