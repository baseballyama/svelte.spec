import { defineTest } from '#harness';

export default defineTest({
	spec: ["source.module.store-subscription"],
	description: "Near miss: $state is a rune even when the module declares a binding named state",
	kind: "compile",
	warnings: [],
});
