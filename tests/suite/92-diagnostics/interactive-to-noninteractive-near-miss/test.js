import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.interactive-to-noninteractive'],
	description: 'An interactive role, or a spread, is fine',
	kind: 'compile',
	warnings: []
});
