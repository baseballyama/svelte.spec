import { defineTest } from '#harness';

export default defineTest({
	spec: ["decl.legacy"],
	description: "A reference to $$restProps marks the component as legacy, so a declaration tag is rejected",
	kind: 'compile-error',
	error: { code: 'declaration_tag_no_legacy_mode' }
});
