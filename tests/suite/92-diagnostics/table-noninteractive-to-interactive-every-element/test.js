import { defineTest } from '#harness';

// One line per entry of the tables of spec/92-annex-c-diagnostics/01-a11y.md; the expected warnings follow from those tables.
export default defineTest({
	spec: ['a11y.noninteractive-to-interactive', 'a11y.misplaced-role'],
	description: 'Every non-interactive element with role=\"button\" is reported (button is not an allowed exception for any element); html is also an invisible element',
	kind: 'compile-warning',
	warnings: ['a11y_distracting_elements', 'a11y_misplaced_role', ...Array(58).fill('a11y_no_noninteractive_element_to_interactive_role')]
});
