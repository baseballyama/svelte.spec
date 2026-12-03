import { defineTest } from '#harness';

// One line per entry of the tables of spec/92-annex-c-diagnostics/01-a11y.md; the expected warnings follow from those tables.
export default defineTest({
	spec: ['a11y.interactive-to-noninteractive'],
	description: 'Every interactive element (and a and area with href) with role=\"presentation\" is reported',
	kind: 'compile-warning',
	warnings: [...Array(18).fill('a11y_no_interactive_element_to_noninteractive_role')]
});
