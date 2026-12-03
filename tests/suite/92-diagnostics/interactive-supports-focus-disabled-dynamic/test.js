import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.interactive-supports-focus', 'a11y.attr.dynamic'],
	description: 'A dynamic disabled or aria-disabled value has the static value null, so the element does not count as disabled and is reported',
	kind: 'compile-warning',
	warnings: ['a11y_interactive_supports_focus', 'a11y_interactive_supports_focus']
});
