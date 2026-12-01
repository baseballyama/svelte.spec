import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.missing-attribute.href'],
	description: 'An a element needs href unless it has a static id or name or aria-disabled',
	kind: 'compile-warning',
	warnings: ['a11y_missing_attribute', 'a11y_missing_attribute', 'a11y_missing_attribute']
});
