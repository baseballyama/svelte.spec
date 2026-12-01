import { defineTest } from '#harness';

export default defineTest({
	spec: ["markup.error.expected-token","markup.element.end-tag-whitespace"],
	description: "An end tag with `/` before `>` is rejected",
	kind: "compile-error",
	error: {"code":"expected_token"}
});
