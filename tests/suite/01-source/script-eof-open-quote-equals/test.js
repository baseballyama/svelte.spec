import { defineTest } from '#harness';

export default defineTest({
	spec: ["source.static-attribute.eof","source.script.eof"],
	description: "The start tag has an error before the end of the source text: the unclosed quote makes \"a an unquoted value, and the = after the white space begins no attribute",
	kind: "compile-error",
	error: {"code":"expected_token"}
});
