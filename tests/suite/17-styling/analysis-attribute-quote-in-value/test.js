import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.attribute"],
	description: "The value of an attribute selector that contains quotes is compared as written (proposed expected failure: the reference strips quote characters from it a second time)",
	kind: 'compile',
	warnings: []
});
