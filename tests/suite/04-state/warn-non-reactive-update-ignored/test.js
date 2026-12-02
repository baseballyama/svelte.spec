import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.warn.non-reactive-update"],
	description: "A svelte-ignore comment before the declaration suppresses non_reactive_update (port of validator/svelte-ignore-non-reactive-update)",
	kind: 'compile',
	warnings: []
});
