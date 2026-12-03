import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.noninteractive-interactions'],
	description: 'Non-interactive elements with recommended interactive handlers are reported (ported from validator/a11y-no-noninteractive-element-interactions)',
	kind: 'compile-warning',
	warnings: ['a11y_no_noninteractive_element_interactions', 'a11y_no_noninteractive_element_interactions', 'a11y_no_noninteractive_element_interactions', 'a11y_no_noninteractive_element_interactions', 'a11y_no_noninteractive_element_interactions']
});
