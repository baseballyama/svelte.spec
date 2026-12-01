import { defineTest } from '#harness';

export default defineTest({
spec: ["source.export.let-runes"],
	description: "export let in legacy mode declares a prop (near miss)",
	kind: 'compile',
	warnings: []
});
