import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.aria-type.string', 'a11y.aria-type.id-reserved'],
	description: 'An id-typed ARIA attribute must not be empty; it is reported with a11y_incorrect_aria_attribute_type',
	kind: 'compile-warning',
	warnings: ['a11y_incorrect_aria_attribute_type', 'a11y_incorrect_aria_attribute_type']
});
