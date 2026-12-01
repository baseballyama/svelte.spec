import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.syntax.empty-declaration"],
	description: "A declaration with an empty value at the end of a block is rejected",
	kind: 'compile-error',
	error: { code: 'css_empty_declaration' }
});
