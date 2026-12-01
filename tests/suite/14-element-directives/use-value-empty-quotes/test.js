import { defineTest } from '#harness';

export default defineTest({
	spec: ["use.value.invalid"],
	description: "A use: directive with an empty quoted value is directive_invalid_value",
	kind: 'compile-error',
	error: { code: 'directive_invalid_value' }
});
