import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.global.type-after"],
	description: "Near misses of css_type_selector_invalid_placement are accepted: a pseudo-class, pseudo-element, id or attribute selector right after :global(...)",
	kind: 'compile',
	warnings: []
});
