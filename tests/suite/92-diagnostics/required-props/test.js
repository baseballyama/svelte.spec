import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.required-props'],
	description: 'A role with required properties needs all of them',
	kind: 'compile-warning',
	warnings: ['a11y_role_has_required_aria_props']
});
