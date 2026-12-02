import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.class-object-array","css.analysis.class-dynamic"],
	description: "An object with a computed key has unknown classes (ported from the reference test css/clsx-cannot-prune-3)",
	kind: 'compile',
	warnings: []
});
