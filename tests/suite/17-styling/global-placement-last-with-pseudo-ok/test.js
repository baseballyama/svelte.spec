import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.global.placement"],
	description: "Near misses of css_global_invalid_placement are accepted: a :global(...) followed by a pseudo-element or a pseudo-class in the last relative selector of the complex selector",
	kind: 'compile',
	warnings: []
});
