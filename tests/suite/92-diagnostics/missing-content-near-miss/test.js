import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.missing-content'],
	description: 'Text, labels, img with alt, expressions, comments, selectedcontent, blocks and spreads count',
	kind: 'compile',
	warnings: []
});
