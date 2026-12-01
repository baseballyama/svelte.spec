import { defineTest } from '#harness';

export default defineTest({
spec: ["source.export.state-not-reassigned"],
	description: "Exporting $state that is only mutated is allowed (near miss)",
	kind: 'compile',
	warnings: []
});
