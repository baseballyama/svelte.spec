import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.attr.exact-name', 'a11y.required-props'],
	description: 'ARIA-CHECKED does not satisfy the required property aria-checked',
	kind: 'compile-warning',
	warnings: ['a11y_role_has_required_aria_props']
});
