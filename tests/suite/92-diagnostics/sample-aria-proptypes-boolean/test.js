import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.aria-type.boolean', 'a11y.attr.dynamic'],
	description: 'Boolean ARIA attributes accept only "true" and "false"; dynamic values are not checked (ported from validator/a11y-aria-proptypes-boolean)',
	kind: 'compile-warning',
	warnings: ['a11y_incorrect_aria_attribute_type_boolean', 'a11y_incorrect_aria_attribute_type_boolean']
});
