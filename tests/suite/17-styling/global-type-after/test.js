import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.global.type-after"],
	description: "A type selector immediately after :global(...) is rejected",
	kind: 'compile-error',
	error: { code: 'css_type_selector_invalid_placement' }
});
