import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.aria-attributes', 'a11y.misplaced-role'],
	description: 'ARIA attributes and role on an invisible element are reported (ported from validator/a11y-aria-unsupported-element)',
	kind: 'compile-warning',
	warnings: ['a11y_aria_attributes', 'a11y_misplaced_role']
});
