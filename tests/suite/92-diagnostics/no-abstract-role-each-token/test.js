import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.no-abstract-role', 'a11y.unknown-role'],
	description: 'Each token is checked',
	kind: 'compile-warning',
	warnings: ['a11y_no_abstract_role', 'a11y_unknown_role', 'a11y_no_abstract_role']
});
