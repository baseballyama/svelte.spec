import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.noninteractive-interactions'],
	description: 'Non-interactive elements and roles must not have mouse or key handlers',
	kind: 'compile-warning',
	warnings: ['a11y_no_noninteractive_element_interactions', 'a11y_no_noninteractive_element_interactions', 'a11y_no_noninteractive_element_interactions']
});
