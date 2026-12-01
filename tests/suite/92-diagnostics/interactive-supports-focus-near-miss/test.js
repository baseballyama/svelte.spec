import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.interactive-supports-focus'],
	description: 'tabindex, disabled, aria-disabled, aria-hidden, spread or an interactive element suppress the warning',
	kind: 'compile',
	warnings: []
});
