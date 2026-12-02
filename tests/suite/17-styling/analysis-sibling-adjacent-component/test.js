import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.sibling","css.unused.warning"],
	description: "Elements in the children and snippets of a component are possible adjacent siblings of the elements around the component (ported from the reference test css/siblings-combinator-component)",
	kind: 'compile-warning',
	warnings: ["css_unused_selector"]
});
