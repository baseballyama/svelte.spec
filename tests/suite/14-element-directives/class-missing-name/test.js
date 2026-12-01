import { defineTest } from '#harness';

export default defineTest({
	spec: ["class.name.missing"],
	description: "A class: directive with an empty name is directive_missing_name",
	kind: 'compile-error',
	error: { code: 'directive_missing_name' }
});
