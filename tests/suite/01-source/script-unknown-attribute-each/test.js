import { defineTest } from '#harness';

export default defineTest({
spec: ["source.script.unknown-attribute"],
	description: "One warning per unknown attribute",
	kind: 'compile-warning',
	warnings: ["script_unknown_attribute", "script_unknown_attribute"]
});
