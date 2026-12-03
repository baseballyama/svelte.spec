import { defineTest } from '#harness';

// One line per entry of the tables of spec/92-annex-c-diagnostics/01-a11y.md; the expected warnings follow from those tables.
export default defineTest({
	spec: ['a11y.missing-attribute.required'],
	description: 'An attribute that is not listed for the tag name does not satisfy the rule (aria-label on img and iframe, dir on html, title on area and img, alt on object, ALT in upper case)',
	kind: 'compile-warning',
	warnings: [...Array(7).fill('a11y_missing_attribute')]
});
