import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.global.selector-list"],
	description: ":global(div) after a class selector is rejected (ported from the reference test validator/css-invalid-global-placement-4)",
	kind: 'compile-error',
	error: { code: 'css_global_invalid_selector_list' }
});
