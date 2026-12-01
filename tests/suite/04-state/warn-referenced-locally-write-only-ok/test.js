import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.warn.referenced-locally"],
	description: "Assignments and updates are not reads",
	kind: 'compile',
	warnings: []
});
