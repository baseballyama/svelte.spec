import { defineTest } from '#harness';

export default defineTest({
	spec: ["source.module.store-subscription","source.module.runes"],
	description: "Rune names are runes even when the module declares state, derived, effect and inspect",
	kind: 'compile',
	warnings: []
});
