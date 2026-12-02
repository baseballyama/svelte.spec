import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.global.block","css.global.block-prefixed","css.global.block-inline","css.global.block-nested","css.unused.warning"],
	description: "Forms of :global blocks; the rules in their blocks are not analyzed (ported from the reference test css/global-block)",
	kind: 'compile-warning',
	warnings: ["css_unused_selector","css_unused_selector"]
});
