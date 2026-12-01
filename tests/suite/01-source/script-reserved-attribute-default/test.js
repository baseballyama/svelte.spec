import { defineTest } from '#harness';

export default defineTest({
spec: ["source.script.reserved-attribute"],
	description: "The default attribute is reserved on a top-level script element",
	kind: 'compile-error',
	error: { code: "script_reserved_attribute" }
});
