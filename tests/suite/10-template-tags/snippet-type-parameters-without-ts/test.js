import { defineTest } from '#harness';

export default defineTest({
	spec: ["snippet.syntax.type-parameters"],
	description: "Type parameters are not accepted without lang=\"ts\"",
	kind: "compile-error",
	error: {"code":"expected_token"}
});
