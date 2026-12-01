import { defineTest } from '#harness';

export default defineTest({
	spec: ["markup.error.unexpected-eof","markup.comment.unterminated"],
	description: "Source text ending right after `<!--` is rejected with unexpected_eof",
	kind: "compile-error",
	error: {"code":"unexpected_eof"}
});
