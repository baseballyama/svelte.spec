import { defineTest } from '#harness';

// One line per entry of the tables of spec/92-annex-c-diagnostics/01-a11y.md; the expected warnings follow from those tables.
export default defineTest({
	spec: ['a11y.aria-type.token', 'a11y.aria-type.tokenlist'],
	description: 'A token allowed for another ARIA attribute is not accepted by a token or tokenlist attribute that does not list it',
	kind: 'compile-warning',
	warnings: [...Array(7).fill('a11y_incorrect_aria_attribute_type_token'), ...Array(4).fill('a11y_incorrect_aria_attribute_type_tokenlist')]
});
