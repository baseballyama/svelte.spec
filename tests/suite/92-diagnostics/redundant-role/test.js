import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.redundant-role'],
	description: 'A role equal to the implicit role is redundant',
	kind: 'compile-warning',
	warnings: ['a11y_no_redundant_roles', 'a11y_no_redundant_roles', 'a11y_no_redundant_roles', 'a11y_no_redundant_roles']
});
