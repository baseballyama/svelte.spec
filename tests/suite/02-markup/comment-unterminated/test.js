import { defineTest } from '#harness';

export default defineTest({
	spec: ["markup.comment.unterminated"],
	description: "A comment without `-->` is rejected",
	kind: "compile-error",
	error: {"code":"expected_token"}
});
