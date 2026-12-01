import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.static-interactions'],
	description: 'Non-interactive handlers, presentation, dynamic or known roles, aria-hidden and spreads suppress the warning',
	kind: 'compile',
	warnings: []
});
