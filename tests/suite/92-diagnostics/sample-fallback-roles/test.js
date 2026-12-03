import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.role.effective', 'a11y.unknown-role', 'a11y.no-abstract-role', 'a11y.noninteractive-tabindex', 'a11y.static-interactions', 'a11y.supports-props.explicit'],
	description: 'Fallback role lists: every token is checked and the first known non-abstract token is the effective role (ported from validator/a11y-fallback-roles)',
	kind: 'compile-warning',
	warnings: [
		'a11y_no_abstract_role',
		'a11y_no_abstract_role',
		'a11y_no_abstract_role',
		'a11y_no_noninteractive_tabindex',
		'a11y_no_noninteractive_tabindex',
		'a11y_no_static_element_interactions',
		'a11y_no_static_element_interactions',
		'a11y_no_static_element_interactions',
		'a11y_no_static_element_interactions',
		'a11y_role_supports_aria_props',
		'a11y_unknown_role',
		'a11y_unknown_role',
		'a11y_unknown_role',
		'a11y_unknown_role',
		'a11y_unknown_role',
		'a11y_unknown_role'
	]
});
