import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.interactive-to-noninteractive'],
	description: 'a and area with an href attribute of any value (dynamic, without value, empty) are interactive',
	kind: 'compile-warning',
	warnings: ['a11y_invalid_attribute', 'a11y_no_interactive_element_to_noninteractive_role', 'a11y_no_interactive_element_to_noninteractive_role', 'a11y_no_interactive_element_to_noninteractive_role', 'a11y_no_interactive_element_to_noninteractive_role', 'a11y_no_interactive_element_to_noninteractive_role']
});
