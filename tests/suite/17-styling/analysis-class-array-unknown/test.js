import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.class-object-array","css.analysis.class-dynamic"],
	description: "An array element that is an identifier has unknown classes (ported from the reference test css/clsx-cannot-prune-1)",
	kind: 'compile',
	warnings: []
});
