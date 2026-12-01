import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.redundant-role'],
	description: 'The implicit role of menuitem depends on its type',
	kind: 'compile-warning',
	warnings: ['a11y_no_redundant_roles']
});
