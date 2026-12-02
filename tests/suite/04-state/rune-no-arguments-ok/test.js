import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.rune.no-arguments"],
	description: "Near miss: $props, $props.id and $effect.tracking without arguments are accepted",
	kind: 'compile',
	warnings: []
});
