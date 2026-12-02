import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.nesting","css.unused.warning"],
	description: "Nested rules with implicit and explicit nesting selectors (ported from the reference test css/nested-css)",
	kind: 'compile-warning',
	warnings: ["css_unused_selector","css_unused_selector","css_unused_selector","css_unused_selector","css_unused_selector","css_unused_selector","css_unused_selector"]
});
