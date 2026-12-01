import { defineTest } from '#harness';

export default defineTest({
spec: ["source.module.state-export-ok"],
	description: "Exporting state that is only mutated (near miss)",
	kind: 'compile',
	warnings: []
});
