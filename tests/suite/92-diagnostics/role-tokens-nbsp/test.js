import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.role.tokens'],
	description: 'U+00A0 does not separate role tokens',
	kind: 'compile-warning',
	warnings: ['a11y_unknown_role', 'a11y_no_noninteractive_tabindex', 'a11y_no_static_element_interactions']
});
