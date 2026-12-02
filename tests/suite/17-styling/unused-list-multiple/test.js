import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.unused.list-entry","css.unused.warning"],
	description: "Each unused entry of several lists is reported (ported from the reference test css/unused-selector-multiple)",
	kind: 'compile-warning',
	warnings: ["a11y_missing_content","a11y_missing_content","css_unused_selector","css_unused_selector","css_unused_selector","css_unused_selector","css_unused_selector","css_unused_selector","css_unused_selector","css_unused_selector","css_unused_selector"]
});
