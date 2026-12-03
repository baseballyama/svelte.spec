import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.missing-attribute.href', 'a11y.aria-type.boolean'],
	description: 'An empty name, a dynamic name, aria-disabled other than exactly "true" and a dynamic aria-disabled do not suppress the warning; xlink:href counts as href',
	kind: 'compile-warning',
	warnings: ['a11y_missing_attribute', 'a11y_missing_attribute', 'a11y_missing_attribute', 'a11y_missing_attribute', 'a11y_incorrect_aria_attribute_type_boolean']
});
