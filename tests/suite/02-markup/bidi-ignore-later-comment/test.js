import { defineTest } from '#harness';

export default defineTest({
	spec: ["text.warning.bidi-ignore"],
	description: "A svelte-ignore comment after the text does not suppress the warning",
	kind: "compile-warning",
	warnings: ["bidirectional_control_characters"]
});
