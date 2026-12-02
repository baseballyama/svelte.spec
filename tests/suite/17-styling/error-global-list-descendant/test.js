import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.global.selector"],
	description: "A :global(...) list after a descendant combinator is rejected; an escaped comma is not a list (ported from the reference test validator/css-invalid-global-selector)",
	kind: 'compile-error',
	error: { code: 'css_global_invalid_selector' }
});
