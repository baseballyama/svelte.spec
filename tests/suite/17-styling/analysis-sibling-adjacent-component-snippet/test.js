import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.sibling"],
	description: "An element in a snippet passed to a component may be the adjacent sibling of the element before the component (ported from the reference test css/siblings-combinator-component-named-snippet)",
	kind: 'compile',
	warnings: []
});
