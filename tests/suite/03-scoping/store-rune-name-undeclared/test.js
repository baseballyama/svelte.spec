import { defineTest } from '#harness';

export default defineTest({
	spec: ["store.sub.rune-name-undeclared"],
	description: "Rune names whose store name is not declared are runes",
	kind: 'compile',
	warnings: []
});
