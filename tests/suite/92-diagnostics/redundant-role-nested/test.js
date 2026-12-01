import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.redundant-role.nested'],
	description: 'header role=banner and footer role=contentinfo are redundant outside section/article',
	kind: 'compile-warning',
	warnings: ['a11y_no_redundant_roles', 'a11y_no_redundant_roles', 'a11y_no_redundant_roles']
});
