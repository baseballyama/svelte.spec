import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.missing-attribute.href', 'a11y.invalid-attribute'],
	description: 'The href rules of a apply to an SVG a element, including xlink:href (ported from validator/a11y-anchor-in-svg-is-valid)',
	kind: 'compile-warning',
	warnings: ['a11y_invalid_attribute', 'a11y_invalid_attribute', 'a11y_missing_attribute']
});
