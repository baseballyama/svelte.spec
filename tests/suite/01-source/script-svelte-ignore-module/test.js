import { defineTest } from '#harness';

export default defineTest({
	spec: ["source.script.svelte-ignore"],
	description: "A svelte-ignore comment before the module script suppresses analysis warnings in it",
	kind: "compile",
	warnings: [],
});
