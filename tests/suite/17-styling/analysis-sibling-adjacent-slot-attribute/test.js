import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.sibling","css.unused.warning"],
	description: "Elements with a slot attribute in the children of a component are siblings of the elements around the component, but not of each other (ported from the reference test css/siblings-combinator-slot)",
	kind: 'compile-warning',
	warnings: ["css_unused_selector"]
});
