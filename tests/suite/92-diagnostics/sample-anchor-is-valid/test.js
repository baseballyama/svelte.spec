import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.missing-attribute.href', 'a11y.invalid-attribute'],
	description: 'An a element without href, or with an empty, "#" or javascript: href, is reported (ported from validator/a11y-anchor-is-valid)',
	kind: 'compile-warning',
	warnings: ['a11y_invalid_attribute', 'a11y_invalid_attribute', 'a11y_invalid_attribute', 'a11y_missing_attribute', 'a11y_missing_attribute', 'a11y_missing_attribute']
});
