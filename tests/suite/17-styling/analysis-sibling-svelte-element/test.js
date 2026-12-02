import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.sibling","css.unused.warning","css.analysis.type"],
	description: "A svelte:element is a probable sibling and may match any type (ported from the reference test css/general-siblings-combinator-svelteelement)",
	kind: 'compile-warning',
	warnings: ["css_unused_selector"]
});
