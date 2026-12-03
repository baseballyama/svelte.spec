import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.aria-type.tristate', 'a11y.attr.dynamic'],
	description: 'Tristate ARIA attributes accept only "true", "false" and "mixed" (ported from validator/a11y-aria-proptypes-tristate)',
	kind: 'compile-warning',
	warnings: ['a11y_incorrect_aria_attribute_type_tristate', 'a11y_incorrect_aria_attribute_type_tristate']
});
