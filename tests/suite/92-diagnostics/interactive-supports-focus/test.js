import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.interactive-supports-focus'],
	description: 'A static element with an interactive role and interactive handlers needs tabindex',
	kind: 'compile-warning',
	warnings: ['a11y_interactive_supports_focus']
});
