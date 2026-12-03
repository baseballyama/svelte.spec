import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.role.effective', 'a11y.static-interactions'],
	description: 'When no token is a known non-abstract role, the effective role is the whole value, unlowercased and unsplit: "WIDGET" and "bogus widget" are not ARIA roles (unlike "widget", which is abstract), so a11y_no_static_element_interactions is emitted for them',
	kind: 'compile-warning',
	warnings: ['a11y_no_abstract_role', 'a11y_no_abstract_role', 'a11y_no_static_element_interactions', 'a11y_no_static_element_interactions', 'a11y_unknown_role']
});
