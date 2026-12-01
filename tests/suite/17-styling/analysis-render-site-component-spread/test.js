import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.descendant", "css.analysis.snippet"],
	description: "A component with a spread attribute may render every snippet of the component",
	kind: 'compile',
	warnings: []
});
