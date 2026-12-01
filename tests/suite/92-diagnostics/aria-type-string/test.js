import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.aria-type.string'],
	description: 'A string-typed ARIA attribute must not be empty',
	kind: 'compile-warning',
	warnings: ['a11y_incorrect_aria_attribute_type', 'a11y_incorrect_aria_attribute_type']
});
