import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.global.selector-list"],
	description: ":global(type) after another simple selector is rejected",
	kind: 'compile-error',
	error: { code: 'css_global_invalid_selector_list' }
});
