import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.aria-type.boolean'],
	description: 'A boolean ARIA attribute must be exactly true or false',
	kind: 'compile-warning',
	warnings: ['a11y_incorrect_aria_attribute_type_boolean', 'a11y_incorrect_aria_attribute_type_boolean', 'a11y_incorrect_aria_attribute_type_boolean']
});
