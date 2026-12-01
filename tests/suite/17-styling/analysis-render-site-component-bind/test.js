import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.descendant", "css.analysis.snippet"],
	description: "A component with a bind: directive may render every snippet of the component",
	kind: 'compile',
	warnings: []
});
