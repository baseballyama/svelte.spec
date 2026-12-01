import { defineTest } from '#harness';

export default defineTest({
	spec: ["source.script.svelte-ignore-parse"],
	description: "script_unknown_attribute is emitted while parsing and is not suppressed",
	kind: "compile",
	warnings: ["script_unknown_attribute"],
});
