import { defineTest } from '#harness';

// One line per entry of the tables of spec/92-annex-c-diagnostics/01-a11y.md; the expected warnings follow from those tables.
export default defineTest({
	spec: ['a11y.redundant-role'],
	description: "The implicit role of menuitem depends on its type: command, checkbox and radio give menuitem, menuitemcheckbox and menuitemradio, so those roles are reported as redundant",
	kind: 'compile-warning',
	warnings: [...Array(3).fill('a11y_no_redundant_roles')]
});
