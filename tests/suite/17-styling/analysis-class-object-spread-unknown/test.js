import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.class-object-array","css.analysis.class-dynamic"],
	description: "An object with a spread property has unknown classes (ported from the reference test css/clsx-cannot-prune-2)",
	kind: 'compile',
	warnings: []
});
