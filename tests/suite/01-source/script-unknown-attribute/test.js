import { defineTest } from '#harness';

export default defineTest({
spec: ["source.script.unknown-attribute"],
	description: "An unknown attribute on a top-level script element",
	kind: 'compile-warning',
	warnings: ["script_unknown_attribute"]
});
