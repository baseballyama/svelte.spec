import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.noninteractive-interactions'],
	description: 'Other handlers, contenteditable, aria-hidden, presentation roles and spreads suppress the warning',
	kind: 'compile',
	warnings: []
});
