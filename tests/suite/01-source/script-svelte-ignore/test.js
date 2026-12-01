import { defineTest } from '#harness';

export default defineTest({
	spec: ["source.script.svelte-ignore"],
	description: "A svelte-ignore comment before the instance script suppresses analysis warnings in the whole script",
	kind: "compile",
	warnings: [],
});
