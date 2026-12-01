import { defineTest } from '#harness';

export default defineTest({
	spec: ["markup.comment.unterminated"],
	description: "`<!-->` is not a complete comment",
	kind: "compile-error",
	error: {"code":"expected_token"}
});
