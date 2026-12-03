import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.invalid-attribute'],
	description: 'href takes precedence over xlink:href; an href without value is not checked; character references are decoded before the javascript: test',
	kind: 'compile-warning',
	warnings: ['a11y_invalid_attribute', 'a11y_invalid_attribute']
});
