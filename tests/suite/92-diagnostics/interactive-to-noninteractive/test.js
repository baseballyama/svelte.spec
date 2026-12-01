import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.interactive-to-noninteractive'],
	description: 'An interactive element must not get a non-interactive or presentation role',
	kind: 'compile-warning',
	warnings: ['a11y_no_interactive_element_to_noninteractive_role', 'a11y_no_interactive_element_to_noninteractive_role']
});
