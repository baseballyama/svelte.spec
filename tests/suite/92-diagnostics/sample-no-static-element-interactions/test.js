import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.static-interactions'],
	description: 'Static elements with interactive handlers and no role are reported (ported from validator/a11y-no-static-element-interactions)',
	kind: 'compile-warning',
	warnings: ['a11y_no_static_element_interactions', 'a11y_no_static_element_interactions', 'a11y_no_static_element_interactions', 'a11y_no_static_element_interactions', 'a11y_no_static_element_interactions']
});
