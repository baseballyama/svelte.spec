import { defineTest } from '#harness';

export default defineTest({
	spec: ["text.warning.bidi-ignore"],
	description: "A svelte-ignore comment anywhere earlier in the same fragment suppresses the warning for text",
	kind: "compile",
	warnings: []
});
