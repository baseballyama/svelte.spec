import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.escapes", "css.analysis.attribute"],
	description: "The name of an attribute selector is compared by its value, with a non-hexadecimal escape replaced by the escaped character (proposed expected failure: the reference keeps the backslash)",
	kind: 'compile',
	warnings: []
});
