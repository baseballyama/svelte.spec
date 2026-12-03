import { defineTest } from '#harness';

// One line per entry of the tables of spec/92-annex-c-diagnostics/01-a11y.md; the expected warnings follow from those tables.
export default defineTest({
	spec: ['a11y.aria-attributes', 'a11y.misplaced-role'],
	description: 'Elements that are not invisible elements (link, title, noscript, template, base, head) are not reported for ARIA or role attributes',
	kind: 'compile',
	warnings: []
});
