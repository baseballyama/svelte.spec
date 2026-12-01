import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.child-component","css.unused.warning"],
	description: "Elements of a child component are not elements of the component",
	kind: 'compile-warning',
	warnings: ["css_unused_selector"]
});
