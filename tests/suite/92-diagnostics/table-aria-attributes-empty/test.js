import { defineTest } from '#harness';

// One line per entry of the tables of spec/92-annex-c-diagnostics/01-a11y.md; the expected warnings follow from those tables.
export default defineTest({
	spec: ['a11y.aria-type.string', 'a11y.aria-type.number', 'a11y.aria-type.boolean', 'a11y.aria-type.idlist', 'a11y.aria-type.integer', 'a11y.aria-type.token', 'a11y.aria-type.tokenlist', 'a11y.aria-type.tristate', 'a11y.aria-type.id-reserved'],
	description: 'An empty value of each ARIA attribute is reported with the code of its value type (id is reported as a11y_incorrect_aria_attribute_type)',
	kind: 'compile-warning',
	warnings: [...Array(14).fill('a11y_incorrect_aria_attribute_type'), ...Array(12).fill('a11y_incorrect_aria_attribute_type_boolean'), ...Array(5).fill('a11y_incorrect_aria_attribute_type_idlist'), ...Array(9).fill('a11y_incorrect_aria_attribute_type_integer'), ...Array(7).fill('a11y_incorrect_aria_attribute_type_token'), ...Array(2).fill('a11y_incorrect_aria_attribute_type_tokenlist'), ...Array(2).fill('a11y_incorrect_aria_attribute_type_tristate')]
});
