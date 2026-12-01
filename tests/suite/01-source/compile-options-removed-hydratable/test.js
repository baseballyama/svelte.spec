import { defineTest } from '#harness';

export default defineTest({
spec: ["options.compile.removed-warning"],
	description: "hydratable is ignored with a warning",
	kind: 'compile-warning',
	compileOptions: {"hydratable":true},
	warnings: ["options_removed_hydratable"]
});
