import { defineTest } from '#harness';

export default defineTest({
	spec: ["text.warning.bidi"],
	description: "Bidirectional control characters in an attribute value warn, also when written as references",
	kind: "compile-warning",
	warnings: ["bidirectional_control_characters"]
});
