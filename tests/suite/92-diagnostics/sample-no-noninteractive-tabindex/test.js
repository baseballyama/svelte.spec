import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.noninteractive-tabindex'],
	description: 'tabindex on non-interactive elements is reported (ported from validator/a11y-no-noninteractive-tabindex)',
	kind: 'compile-warning',
	warnings: ['a11y_no_noninteractive_tabindex', 'a11y_no_noninteractive_tabindex', 'a11y_no_noninteractive_tabindex', 'a11y_no_noninteractive_tabindex']
});
