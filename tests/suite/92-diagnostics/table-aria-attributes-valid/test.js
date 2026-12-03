import { defineTest } from '#harness';

// One line per entry of the tables of spec/92-annex-c-diagnostics/01-a11y.md; the expected warnings follow from those tables.
export default defineTest({
	spec: ['a11y.unknown-aria-attribute', 'a11y.aria-type.string', 'a11y.aria-type.number', 'a11y.aria-type.boolean', 'a11y.aria-type.idlist', 'a11y.aria-type.integer', 'a11y.aria-type.token', 'a11y.aria-type.tokenlist', 'a11y.aria-type.tristate'],
	description: 'Each of the 51 ARIA attributes is known and accepts a valid value of its value type (on svelte:element, which has no implicit role)',
	kind: 'compile',
	warnings: []
});
