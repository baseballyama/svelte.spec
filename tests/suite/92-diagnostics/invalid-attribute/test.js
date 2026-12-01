import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.invalid-attribute'],
	description: 'href must not be empty, # or a javascript: URL',
	kind: 'compile-warning',
	warnings: ['a11y_invalid_attribute', 'a11y_invalid_attribute', 'a11y_invalid_attribute', 'a11y_invalid_attribute', 'a11y_invalid_attribute']
});
