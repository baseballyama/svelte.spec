import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.role.tokens'],
	description: 'Only ASCII letters are lowercased: KELVIN SIGN does not become k',
	kind: 'compile-warning',
	warnings: ['a11y_unknown_role']
});
