import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.global.selector-list"],
	description: ":global(h1) after a pseudo-element is rejected; other arguments are not (ported from the reference test validator/css-invalid-global-selector-list)",
	kind: 'compile-error',
	error: { code: 'css_global_invalid_selector_list' }
});
