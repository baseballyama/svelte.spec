import { defineTest } from '#harness';

// One line per entry of the tables of spec/92-annex-c-diagnostics/01-a11y.md; the expected warnings follow from those tables.
export default defineTest({
	spec: ['a11y.required-props'],
	description: 'Elements that the semantic role table does not list for a role are reported for its missing required properties: wrong input type, type with other case, no type, other elements',
	kind: 'compile-warning',
	warnings: [...Array(9).fill('a11y_role_has_required_aria_props')]
});
