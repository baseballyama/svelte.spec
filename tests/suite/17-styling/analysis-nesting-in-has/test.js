import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.nesting","css.analysis.has","css.unused.warning"],
	description: "A nesting selector inside :has(...) and after a leading combinator (ported from the reference test css/nesting-selectors)",
	kind: 'compile-warning',
	warnings: ["css_unused_selector","css_unused_selector","css_unused_selector"]
});
