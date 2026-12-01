import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.global.selector"],
	description: ":global(...) with several selectors inside a compound selector is rejected",
	kind: 'compile-error',
	error: { code: 'css_global_invalid_selector' }
});
