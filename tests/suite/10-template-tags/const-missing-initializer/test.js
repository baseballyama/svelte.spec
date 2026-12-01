import { defineTest } from '#harness';

export default defineTest({
	spec: ["const.syntax"],
	description: "A const tag without = is rejected with expected_token",
	kind: "compile-error",
	error: {"code":"expected_token"}
});
