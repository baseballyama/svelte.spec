import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.aria-type.tokenlist'],
	description: 'Every token of a tokenlist must be allowed; a leading space yields an empty token',
	kind: 'compile-warning',
	warnings: ['a11y_incorrect_aria_attribute_type_tokenlist', 'a11y_incorrect_aria_attribute_type_tokenlist']
});
