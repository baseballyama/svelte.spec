import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.attr.lowercase-name'],
	description: 'Per-attribute checks use the lowercased name',
	kind: 'compile-warning',
	warnings: ['a11y_accesskey', 'a11y_incorrect_aria_attribute_type_boolean', 'a11y_unknown_role']
});
