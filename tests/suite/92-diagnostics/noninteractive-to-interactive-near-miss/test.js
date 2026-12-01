import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.noninteractive-to-interactive'],
	description: 'The exceptions table and spreads suppress the warning',
	kind: 'compile',
	warnings: []
});
