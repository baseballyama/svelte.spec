import { defineTest } from '#harness';

// One line per entry of the tables of spec/92-annex-c-diagnostics/01-a11y.md; the expected warnings follow from those tables.
export default defineTest({
	spec: ['a11y.redundant-role'],
	description: "For every input type of the implicit role table, a role equal to its implicit role is reported as redundant; with a list attribute, the email, search, tel, text and url types have the implicit role combobox (and number keeps spinbutton)",
	kind: 'compile-warning',
	warnings: [...Array(19).fill('a11y_no_redundant_roles')]
});
