import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.aria-type.integer'],
	description: 'An integer ARIA attribute must convert to an integral number',
	kind: 'compile-warning',
	warnings: ['a11y_incorrect_aria_attribute_type_integer', 'a11y_incorrect_aria_attribute_type_integer', 'a11y_incorrect_aria_attribute_type_integer']
});
