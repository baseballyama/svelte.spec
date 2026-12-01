import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.aria-type.tristate'],
	description: 'A tristate ARIA attribute must be exactly true, false or mixed',
	kind: 'compile-warning',
	warnings: ['a11y_incorrect_aria_attribute_type_tristate', 'a11y_incorrect_aria_attribute_type_tristate']
});
