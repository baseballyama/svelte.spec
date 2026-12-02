import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.attribute","css.analysis.class-static"],
	description: "Class words are separated by any white space, including line breaks (ported from the reference test css/attribute-selector-word-arbitrary-whitespace)",
	kind: 'compile',
	warnings: []
});
