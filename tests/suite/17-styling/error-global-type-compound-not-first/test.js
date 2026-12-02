import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.global.selector-list"],
	description: ":global(div.bar) after a class selector is rejected (ported from the reference test validator/css-invalid-global-placement-5)",
	kind: 'compile-error',
	error: { code: 'css_global_invalid_selector_list' }
});
