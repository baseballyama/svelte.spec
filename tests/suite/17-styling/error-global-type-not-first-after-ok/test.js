import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.global.selector-list"],
	description: ":global(div) first is allowed; after a class selector it is not (ported from the reference test validator/css-invalid-global-placement-6)",
	kind: 'compile-error',
	error: { code: 'css_global_invalid_selector_list' }
});
