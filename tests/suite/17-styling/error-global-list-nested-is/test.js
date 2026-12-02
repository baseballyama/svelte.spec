import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.global.selector"],
	description: "Commas inside :is(...) and :where(...) in :global(...) are not a list; a real list is rejected (ported from the reference test validator/css-invalid-global-selector-2)",
	kind: 'compile-error',
	error: { code: 'css_global_invalid_selector' }
});
