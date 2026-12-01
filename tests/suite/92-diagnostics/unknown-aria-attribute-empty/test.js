import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.unknown-aria-attribute'],
	description: 'aria- alone is not an ARIA attribute',
	kind: 'compile-warning',
	warnings: ['a11y_unknown_aria_attribute']
});
