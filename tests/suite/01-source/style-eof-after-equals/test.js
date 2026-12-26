import { defineTest } from '#harness';

export default defineTest({
	spec: ["source.static-attribute.eof","source.style.eof","source.static-attribute.missing-value"],
	description: "The source text ends after the = (and white space) of an attribute of a top-level style",
	kind: "compile-error",
	error: {"code":"expected_attribute_value"}
});
