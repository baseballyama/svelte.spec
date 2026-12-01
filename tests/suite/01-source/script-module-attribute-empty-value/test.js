import { defineTest } from '#harness';

export default defineTest({
spec: ["source.script.module-value"],
	description: "The module attribute must not have a value, even an empty one",
	kind: 'compile-error',
	error: { code: "script_invalid_attribute_value" }
});
