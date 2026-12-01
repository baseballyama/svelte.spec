import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.syntax.empty-declaration"],
	description: "A declaration whose value is only a comment is rejected",
	kind: 'compile-error',
	error: { code: 'css_empty_declaration' }
});
