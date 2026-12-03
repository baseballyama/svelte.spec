import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.aria-type.token', 'a11y.attr.dynamic'],
	description: 'Token ARIA attributes accept only their allowed tokens, case-insensitively (ported from validator/a11y-aria-proptypes-token)',
	kind: 'compile-warning',
	warnings: ['a11y_incorrect_aria_attribute_type_token', 'a11y_incorrect_aria_attribute_type_token', 'a11y_incorrect_aria_attribute_type_token', 'a11y_incorrect_aria_attribute_type_token']
});
