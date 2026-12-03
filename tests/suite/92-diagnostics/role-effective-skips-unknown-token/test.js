import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.role.effective', 'a11y.static-interactions'],
	description:
		'An unknown token is skipped: in role="bogus button" the effective role is button, an interactive role, so a11y_no_static_element_interactions is not emitted; only the unknown token is reported',
	kind: 'compile-warning',
	warnings: ['a11y_unknown_role']
});
