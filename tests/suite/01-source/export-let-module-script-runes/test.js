import { defineTest } from '#harness';

export default defineTest({
spec: ["source.export.let-runes"],
	description: "export let in the module script is an ordinary module export, also in runes mode",
	kind: 'compile',
	warnings: []
});
