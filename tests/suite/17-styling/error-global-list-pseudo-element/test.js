import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.global.selector"],
	description: "A :global(...) list followed by a pseudo-element is rejected (ported from the reference test validator/css-invalid-global-selector-6)",
	kind: 'compile-error',
	error: { code: 'css_global_invalid_selector' }
});
