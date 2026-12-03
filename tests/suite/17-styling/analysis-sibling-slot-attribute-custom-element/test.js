import { defineTest } from '#harness';

export default defineTest({
	spec: ['css.analysis.sibling'],
	description: 'An element with a slot attribute inside a custom element is an ordinary element and a possible sibling (expected failure: the reference skips every element with a slot attribute)',
	kind: 'compile',
	warnings: []
});
