import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.aria-type.number'],
	description: 'A number-typed ARIA attribute must convert to a number',
	kind: 'compile-warning',
	warnings: ['a11y_incorrect_aria_attribute_type', 'a11y_incorrect_aria_attribute_type']
});
