import { defineTest } from '#harness';

export default defineTest({
	spec: ["source.static-attribute.value-quotes"],
	description: "With a \" after the start tag, the value of context=\"module' extends to that quote, so the start tag does not end where it seems to",
	kind: "compile-error",
	error: {"code":"expected_token"}
});
