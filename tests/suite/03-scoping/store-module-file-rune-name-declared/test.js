import { defineTest } from '#harness';

export default defineTest({
	spec: ["store.sub.module-file"],
	description: "Near miss: in a module, $state is a rune even when state is declared at the top level",
	kind: 'compile',
	warnings: []
});
