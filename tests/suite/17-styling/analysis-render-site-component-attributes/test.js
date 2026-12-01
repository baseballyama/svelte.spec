import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.descendant", "css.analysis.snippet"],
	description: "Only attributes whose value is a single expression tag can make a component unresolved: a mixed text and expression value does not, so the component renders no local snippet, while {n + 1} makes it render every snippet",
	kind: 'compile-warning',
	warnings: ['css_unused_selector']
});
