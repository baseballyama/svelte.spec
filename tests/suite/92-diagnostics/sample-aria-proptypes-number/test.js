import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.aria-type.number', 'a11y.attr.dynamic'],
	description: 'Number ARIA attributes reject empty and non-numeric values; dynamic values are not checked (ported from validator/a11y-aria-proptypes-number)',
	kind: 'compile-warning',
	warnings: ['a11y_incorrect_aria_attribute_type', 'a11y_incorrect_aria_attribute_type', 'a11y_incorrect_aria_attribute_type']
});
