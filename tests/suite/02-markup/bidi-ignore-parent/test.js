import { defineTest } from '#harness';

export default defineTest({
	spec: ["text.warning.bidi-ignore"],
	description: "A svelte-ignore comment before the enclosing element suppresses the warning",
	kind: "compile",
	warnings: []
});
