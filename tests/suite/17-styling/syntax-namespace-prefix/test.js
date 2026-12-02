import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.syntax.accept","css.analysis.type"],
	description: "Type and universal selectors with namespace prefixes; the prefix is ignored by the analysis (ported from the reference test css/namespaced-type-selector)",
	kind: 'compile',
	warnings: []
});
