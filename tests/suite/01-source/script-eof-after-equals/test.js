import { defineTest } from '#harness';

export default defineTest({
	spec: ["source.static-attribute.eof","source.script.eof","source.static-attribute.missing-value"],
	description: "The source text ends directly after the = of an attribute of a top-level script: the missing value is reported, not the end of the source text",
	kind: "compile-error",
	error: {"code":"expected_attribute_value"}
});
