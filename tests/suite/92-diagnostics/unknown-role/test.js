import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.unknown-role'],
	description: 'A role must be an ARIA role',
	kind: 'compile-warning',
	warnings: ['a11y_unknown_role']
});
