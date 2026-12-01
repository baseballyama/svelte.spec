import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.static-interactions'],
	description: 'A static element with interactive handlers must have a role',
	kind: 'compile-warning',
	warnings: ['a11y_no_static_element_interactions', 'a11y_no_static_element_interactions', 'a11y_no_static_element_interactions']
});
