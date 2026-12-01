import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.aria-activedescendant'],
	description: 'A non-interactive element with aria-activedescendant needs tabindex',
	kind: 'compile-warning',
	warnings: ['a11y_aria_activedescendant_has_tabindex']
});
