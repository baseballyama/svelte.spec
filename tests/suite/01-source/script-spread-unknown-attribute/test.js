import { defineTest } from '#harness';

export default defineTest({
	spec: ["source.script.unknown-attribute","source.script.static-attributes"],
	description: "A spread-like {...x} in a top-level script start tag is a static attribute with an unknown name",
	kind: 'compile-warning',
	warnings: ["script_unknown_attribute"]
});
