import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.global.selector-list"],
	description: "A second :global(type) in a compound selector is rejected",
	kind: 'compile-error',
	error: { code: 'css_global_invalid_selector_list' }
});
