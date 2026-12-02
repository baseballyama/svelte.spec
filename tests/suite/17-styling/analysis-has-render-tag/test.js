import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.has","css.analysis.snippet","css.unused.warning"],
	description: ":has(...) looks into rendered snippets, for descendants and for siblings (ported from the reference test css/has-with-render-tag)",
	kind: 'compile-warning',
	warnings: ["css_unused_selector"]
});
