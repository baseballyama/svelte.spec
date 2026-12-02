import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.unused.list-entry","css.syntax.accept","css.unused.warning"],
	description: "Comments containing commas between complex selectors (ported from the reference test css/unused-selector-comma-in-comment)",
	kind: 'compile-warning',
	warnings: ["css_unused_selector","css_unused_selector","css_unused_selector","css_unused_selector"]
});
