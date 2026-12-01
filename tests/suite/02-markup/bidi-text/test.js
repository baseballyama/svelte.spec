import { defineTest } from '#harness';

export default defineTest({
	spec: ["text.warning.bidi"],
	description: "Bidirectional control characters in text warn once per run",
	kind: "compile-warning",
	warnings: ["bidirectional_control_characters","bidirectional_control_characters"]
});
