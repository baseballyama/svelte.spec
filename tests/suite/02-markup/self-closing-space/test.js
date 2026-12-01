import { defineTest } from '#harness';

export default defineTest({
	spec: ["markup.self-closing.space"],
	description: "`/` and `>` must be adjacent",
	kind: "compile-error",
	error: {"code":"expected_token"}
});
