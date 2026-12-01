import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.consider-explicit-label'],
	description: 'A label, title, static inert, aria-hidden, spread or content suppress the warning',
	kind: 'compile',
	warnings: []
});
