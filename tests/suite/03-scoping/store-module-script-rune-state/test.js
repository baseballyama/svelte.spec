import { defineTest } from '#harness';

export default defineTest({
	spec: ["store.sub.module-script","store.sub.rune-declared-by-rune"],
	description: "Near miss: $state in the module script with a module binding named state created by $state is a rune",
	kind: 'compile',
	compileOptions: {runes: true},
	warnings: []
});
