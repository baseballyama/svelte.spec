import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.global.block-nested","css.unused.warning"],
	description: ":global blocks and :global(...) nested in a local rule (ported from the reference test css/global-nested-block)",
	kind: 'compile-warning',
	warnings: ["css_unused_selector","css_unused_selector","css_unused_selector"]
});
