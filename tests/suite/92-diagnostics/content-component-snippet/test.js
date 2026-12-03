import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.missing-content', 'a11y.consider-explicit-label'],
	description: 'A component child and a snippet child count as content, even if they render nothing',
	kind: 'compile',
	warnings: []
});
