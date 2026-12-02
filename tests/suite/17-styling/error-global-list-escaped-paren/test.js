import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.global.selector"],
	description: "An escaped parenthesis does not end the argument list (ported from the reference test validator/css-invalid-global-selector-4)",
	kind: 'compile-error',
	error: { code: 'css_global_invalid_selector' }
});
