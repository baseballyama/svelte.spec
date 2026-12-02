import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.global.type-after"],
	description: "A type selector right after :global(...) is rejected; other simple selectors are not (ported from the reference test validator/css-invalid-type-selector-placement)",
	kind: 'compile-error',
	error: { code: 'css_type_selector_invalid_placement' }
});
