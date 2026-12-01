import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.aria-type.idlist'],
	description: 'An idlist ARIA attribute must not be empty',
	kind: 'compile-warning',
	warnings: ['a11y_incorrect_aria_attribute_type_idlist', 'a11y_incorrect_aria_attribute_type_idlist']
});
