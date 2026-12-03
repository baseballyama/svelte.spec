import { defineTest } from '#harness';

// One line per entry of the tables of spec/92-annex-c-diagnostics/01-a11y.md; the expected warnings follow from those tables.
export default defineTest({
	spec: ['a11y.noninteractive-to-interactive'],
	description: 'For every element of the exceptions table, every interactive role without required properties that is not allowed for it is reported (the roles with required properties are in table-noninteractive-to-interactive-required-props)',
	kind: 'compile-warning',
	warnings: [...Array(142).fill('a11y_no_noninteractive_element_to_interactive_role')]
});
