import { defineTest } from '#harness';

// One line per entry of the tables of spec/92-annex-c-diagnostics/01-a11y.md; the expected warnings follow from those tables.
export default defineTest({
	spec: ['a11y.unknown-role', 'a11y.no-abstract-role'],
	description: "Each of the 12 abstract roles is a known role, reported as abstract (on svelte:element) and not as unknown",
	kind: 'compile-warning',
	warnings: [...Array(12).fill('a11y_no_abstract_role')]
});
