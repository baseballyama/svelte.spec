import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.global.selector"],
	description: ":global(...) with several selectors inside a complex selector is rejected",
	kind: 'compile-error',
	error: { code: 'css_global_invalid_selector' }
});
