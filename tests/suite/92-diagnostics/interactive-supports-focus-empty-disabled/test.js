import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.interactive-supports-focus'],
	description: 'disabled with an empty value does not count as disabled',
	kind: 'compile-warning',
	warnings: ['a11y_interactive_supports_focus']
});
