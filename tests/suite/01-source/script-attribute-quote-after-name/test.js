import { defineTest } from '#harness';

export default defineTest({
spec: ["source.static-attribute.quote"],
	description: "A quote directly after a static attribute name",
	kind: 'compile-error',
	error: { code: "expected_token" }
});
