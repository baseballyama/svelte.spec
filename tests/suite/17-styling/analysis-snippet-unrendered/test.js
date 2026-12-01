import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.snippet"],
	description: "Elements of a snippet are analyzed even if the snippet is never rendered",
	kind: 'compile',
	warnings: []
});
