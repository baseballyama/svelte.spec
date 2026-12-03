import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.aria-activedescendant'],
	description: 'aria-activedescendant on a non-interactive element without tabindex is reported (ported from validator/a11y-aria-activedescendant)',
	kind: 'compile-warning',
	warnings: ['a11y_aria_activedescendant_has_tabindex']
});
