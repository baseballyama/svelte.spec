import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.aria-type.integer', 'a11y.attr.dynamic'],
	description: 'Integer ARIA attributes reject empty and non-integral values; dynamic values are not checked (ported from validator/a11y-aria-proptypes-integer)',
	kind: 'compile-warning',
	warnings: ['a11y_incorrect_aria_attribute_type_integer', 'a11y_incorrect_aria_attribute_type_integer', 'a11y_incorrect_aria_attribute_type_integer']
});
