import { defineTest } from '#harness';

// One line per entry of the tables of spec/92-annex-c-diagnostics/01-a11y.md; the expected warnings follow from those tables.
export default defineTest({
	spec: ['a11y.unknown-role', 'a11y.no-abstract-role'],
	description: "Each of the 127 non-abstract ARIA roles is known: none is reported (on svelte:element)",
	kind: 'compile',
	warnings: []
});
