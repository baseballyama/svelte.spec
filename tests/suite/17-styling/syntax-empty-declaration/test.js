import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.syntax.empty-declaration"],
	description: "A declaration with an empty value is rejected",
	kind: 'compile-error',
	error: { code: 'css_empty_declaration' }
});
