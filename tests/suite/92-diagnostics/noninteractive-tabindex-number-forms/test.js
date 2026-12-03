import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.noninteractive-tabindex', 'a11y.positive-tabindex'],
	description: 'On a non-interactive element, tabindex values whose ToNumber is at least 0 are reported (white space only, -0, no value, Infinity); -0.5 is not',
	kind: 'compile-warning',
	warnings: ['a11y_no_noninteractive_tabindex', 'a11y_no_noninteractive_tabindex', 'a11y_no_noninteractive_tabindex', 'a11y_no_noninteractive_tabindex', 'a11y_positive_tabindex', 'a11y_positive_tabindex']
});
