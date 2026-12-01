import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.sibling"],
	description: "Render tags contribute the elements of their snippets as siblings",
	kind: 'compile',
	warnings: []
});
