import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.class-object-array","css.unused.warning"],
	description: "Classes of array and object class values are known (ported from the reference test css/clsx-can-prune)",
	kind: 'compile-warning',
	warnings: ["css_unused_selector"]
});
