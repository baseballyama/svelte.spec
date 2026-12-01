import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.role.effective', 'a11y.static-interactions'],
	description: 'When no token is a known role, the effective role is the whole value',
	kind: 'compile-warning',
	warnings: ['a11y_unknown_role']
});
