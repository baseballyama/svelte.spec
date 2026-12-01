import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.export.not-reassigned"],
	description: "Exporting state that is never reassigned is accepted",
	kind: 'compile',
	warnings: []
});
