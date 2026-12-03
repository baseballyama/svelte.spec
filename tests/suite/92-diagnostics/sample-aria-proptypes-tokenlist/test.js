import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.aria-type.tokenlist', 'a11y.attr.dynamic'],
	description: 'Tokenlist ARIA attributes accept only lists of their allowed tokens (ported from validator/a11y-aria-proptypes-tokenlist)',
	kind: 'compile-warning',
	warnings: ['a11y_incorrect_aria_attribute_type_tokenlist', 'a11y_incorrect_aria_attribute_type_tokenlist', 'a11y_incorrect_aria_attribute_type_tokenlist', 'a11y_incorrect_aria_attribute_type_tokenlist', 'a11y_incorrect_aria_attribute_type_tokenlist']
});
