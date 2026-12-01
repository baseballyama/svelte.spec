import { defineTest } from '#harness';

export default defineTest({
	spec: ["style.name.missing"],
	description: "A style: directive with an empty name is directive_missing_name",
	kind: 'compile-error',
	error: { code: 'directive_missing_name' }
});
