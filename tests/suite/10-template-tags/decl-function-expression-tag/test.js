import { defineTest } from '#harness';

export default defineTest({
	spec: ["decl.syntax.not-declaration"],
	description: "A tag whose content starts with function is an expression tag, not a declaration tag (ported from validator/declaration-tag-invalid-function)",
	kind: 'compile',
});
