import { defineTest } from '#harness';

export default defineTest({
	spec: ["markup.error.expected-token"],
	description: "An expression tag without `}` is rejected",
	kind: "compile-error",
	error: {"code":"expected_token"}
});
