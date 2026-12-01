import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.misplaced-role'],
	description: 'meta must not have a role',
	kind: 'compile-warning',
	warnings: ['a11y_misplaced_role']
});
