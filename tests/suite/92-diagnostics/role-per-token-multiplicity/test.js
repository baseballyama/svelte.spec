import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.redundant-role', 'a11y.redundant-role.nested', 'a11y.required-props', 'a11y.interactive-supports-focus', 'a11y.interactive-to-noninteractive', 'a11y.noninteractive-to-interactive'],
	description: 'Each per-token role check emits its code once per matching token',
	kind: 'compile-warning',
	warnings: ['a11y_no_redundant_roles', 'a11y_no_redundant_roles', 'a11y_no_redundant_roles', 'a11y_no_redundant_roles', 'a11y_role_has_required_aria_props', 'a11y_role_has_required_aria_props', 'a11y_interactive_supports_focus', 'a11y_interactive_supports_focus', 'a11y_no_interactive_element_to_noninteractive_role', 'a11y_no_interactive_element_to_noninteractive_role', 'a11y_no_noninteractive_element_to_interactive_role', 'a11y_no_noninteractive_element_to_interactive_role']
});
