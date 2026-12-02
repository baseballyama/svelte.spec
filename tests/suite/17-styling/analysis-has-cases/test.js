import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.has","css.unused.warning"],
	description: ":has(...) with descendant, child and sibling arguments, globals, nesting and selector lists (ported from the reference test css/has)",
	kind: 'compile-warning',
	warnings: ["css_unused_selector","css_unused_selector","css_unused_selector","css_unused_selector","css_unused_selector","css_unused_selector","css_unused_selector","css_unused_selector","css_unused_selector","css_unused_selector","css_unused_selector","css_unused_selector","css_unused_selector","css_unused_selector","css_unused_selector","css_unused_selector","css_unused_selector"]
});
