import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.descendant","css.analysis.snippet"],
	description: "An element in a snippet has the ancestors of the render sites of the snippet",
	kind: 'compile',
	warnings: []
});
