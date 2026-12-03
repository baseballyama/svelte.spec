import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.required-props'],
	description: 'Roles without their required ARIA properties are reported (ported from validator/a11y-role-has-required-aria-props)',
	kind: 'compile-warning',
	warnings: ['a11y_role_has_required_aria_props', 'a11y_role_has_required_aria_props', 'a11y_role_has_required_aria_props', 'a11y_role_has_required_aria_props']
});
