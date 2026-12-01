import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.redundant-role'],
	description: 'An input with list and a text-like type has the implicit role combobox',
	kind: 'compile-warning',
	warnings: ['a11y_no_redundant_roles']
});
