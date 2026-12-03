import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.consider-explicit-label', 'a11y.aria-type.boolean'],
	description: 'Only aria-hidden="true" (exactly) and a static inert suppress a11y_consider_explicit_label: aria-hidden="false", aria-hidden without value, aria-hidden="TRUE" and a dynamic inert do not',
	kind: 'compile-warning',
	warnings: ['a11y_consider_explicit_label', 'a11y_consider_explicit_label', 'a11y_consider_explicit_label', 'a11y_consider_explicit_label', 'a11y_incorrect_aria_attribute_type_boolean', 'a11y_incorrect_aria_attribute_type_boolean']
});
