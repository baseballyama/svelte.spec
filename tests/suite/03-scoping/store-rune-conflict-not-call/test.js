import { defineTest } from '#harness';

export default defineTest({
	spec: ["store.sub.rune-conflict","store.sub.rune-name-declared"],
	description: "Near miss: a store named state that is read without a call does not warn",
	kind: 'compile',
	warnings: []
});
