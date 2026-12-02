import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.unused.global","css.unused.warning"],
	description: "A :global(...) prefix does not make a selector with a local part used (ported from the reference test css/global-with-unused-descendant)",
	kind: 'compile-warning',
	warnings: ["css_unused_selector"]
});
