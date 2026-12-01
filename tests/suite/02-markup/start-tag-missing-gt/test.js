import { defineTest } from '#harness';

export default defineTest({
	spec: ["markup.error.expected-token"],
	description: "A start tag that is not closed by `>` is rejected",
	kind: "compile-error",
	error: {"code":"expected_token"}
});
