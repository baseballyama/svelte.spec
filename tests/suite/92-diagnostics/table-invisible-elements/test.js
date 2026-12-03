import { defineTest } from '#harness';

// One line per entry of the tables of spec/92-annex-c-diagnostics/01-a11y.md; the expected warnings follow from those tables.
export default defineTest({
	spec: ['a11y.aria-attributes', 'a11y.misplaced-role'],
	description: 'Each invisible element (meta, html, script, style) is reported for an ARIA attribute and for a role attribute',
	kind: 'compile-warning',
	warnings: [...Array(4).fill('a11y_aria_attributes'), ...Array(4).fill('a11y_misplaced_role')]
});
