import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.attr.exact-name'],
	description: 'Attribute lookups are case-sensitive: ALT is not alt',
	kind: 'compile-warning',
	warnings: ['a11y_missing_attribute']
});
