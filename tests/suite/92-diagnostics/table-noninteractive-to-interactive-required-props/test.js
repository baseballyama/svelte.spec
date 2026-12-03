import { defineTest } from '#harness';

// One line per entry of the tables of spec/92-annex-c-diagnostics/01-a11y.md; the expected warnings follow from those tables.
export default defineTest({
	spec: ['a11y.noninteractive-to-interactive'],
	description: 'For every element of the exceptions table that is non-interactive, every interactive role with required properties (given with those properties) that is not allowed for it is reported; li allows option and treeitem',
	kind: 'compile-warning',
	warnings: [...Array(58).fill('a11y_no_noninteractive_element_to_interactive_role')]
});
