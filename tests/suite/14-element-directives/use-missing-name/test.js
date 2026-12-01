import { defineTest } from '#harness';

export default defineTest({
	spec: ["use.name.missing"],
	description: "A use: directive with an empty name is directive_missing_name",
	kind: 'compile-error',
	error: { code: 'directive_missing_name' }
});
