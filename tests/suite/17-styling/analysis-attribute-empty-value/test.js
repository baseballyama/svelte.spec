import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.attribute","css.unused.warning"],
	description: "An empty attribute selector value does not match a non-empty value (ported from the reference test css/unused-selector-empty-attribute)",
	kind: 'compile-warning',
	warnings: ["css_unused_selector"]
});
