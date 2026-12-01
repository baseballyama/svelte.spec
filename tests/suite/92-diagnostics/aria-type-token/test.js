import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.aria-type.token'],
	description: 'A token ARIA attribute must be one of its allowed tokens',
	kind: 'compile-warning',
	warnings: ['a11y_incorrect_aria_attribute_type_token', 'a11y_incorrect_aria_attribute_type_token']
});
