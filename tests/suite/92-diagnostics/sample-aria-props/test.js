import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.unknown-aria-attribute', 'a11y.missing-attribute.input-image'],
	description: 'Misspelled ARIA attributes are reported; aria-braillelabel and aria-brailleroledescription are ARIA attributes (ported from validator/a11y-aria-props)',
	kind: 'compile-warning',
	warnings: ['a11y_missing_attribute', 'a11y_unknown_aria_attribute']
});
