import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.noninteractive-to-interactive'],
	description: 'A non-interactive element must not get an interactive role',
	kind: 'compile-warning',
	warnings: ['a11y_no_noninteractive_element_to_interactive_role', 'a11y_no_noninteractive_element_to_interactive_role']
});
