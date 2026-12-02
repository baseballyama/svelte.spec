import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.snippet"],
	description: "Elements of a snippet exported from the module script are analyzed (ported from the reference test css/snippet-exported)",
	kind: 'compile',
	warnings: []
});
