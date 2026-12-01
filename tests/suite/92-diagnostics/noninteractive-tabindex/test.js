import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.noninteractive-tabindex'],
	description: 'A non-interactive element must not be tabbable',
	kind: 'compile-warning',
	warnings: ['a11y_no_noninteractive_tabindex', 'a11y_no_noninteractive_tabindex', 'a11y_no_noninteractive_tabindex', 'a11y_no_noninteractive_tabindex']
});
