import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.class-static","css.analysis.attribute","css.analysis.descendant","css.analysis.has","css.analysis.escapes","css.unused.warning"],
	description: "Word matching of class names, deep combinator chains, :has(...) compounds and escapes (ported from the reference test css/css-prune-edge-cases)",
	kind: 'compile-warning',
	warnings: ["css_unused_selector","css_unused_selector","css_unused_selector"]
});
