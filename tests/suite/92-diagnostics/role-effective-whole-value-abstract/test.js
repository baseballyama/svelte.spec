import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.role.effective', 'a11y.static-interactions'],
	description: 'Near miss of role-effective-whole-value: when the whole value is exactly the name of an abstract role, the effective role is that abstract role, so a11y_no_static_element_interactions is not emitted',
	kind: 'compile-warning',
	warnings: ['a11y_no_abstract_role']
});
