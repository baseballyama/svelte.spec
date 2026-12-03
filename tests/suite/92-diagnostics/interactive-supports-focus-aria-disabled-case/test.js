import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.interactive-supports-focus'],
	description: 'aria-disabled counts only with the exact value "true": "TRUE" is reported',
	kind: 'compile-warning',
	warnings: ['a11y_incorrect_aria_attribute_type_boolean', 'a11y_interactive_supports_focus']
});
