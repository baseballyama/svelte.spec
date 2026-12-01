import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.required-props'],
	description: 'One warning when some required property is missing',
	kind: 'compile-warning',
	warnings: ['a11y_role_has_required_aria_props', 'a11y_role_has_required_aria_props']
});
