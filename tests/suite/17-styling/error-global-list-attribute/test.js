import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.global.selector"],
	description: "A comma in a quoted attribute value is not a list; a real list is rejected (ported from the reference test validator/css-invalid-global-selector-3)",
	kind: 'compile-error',
	error: { code: 'css_global_invalid_selector' }
});
